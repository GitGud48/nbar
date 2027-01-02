use rug::Complete;

use crate::int::{self, Int};

use super::Poly;
use super::resultant::{PrimeGen, int_mod_u64, mod_inv, mul_mod, reduce_poly_mod};

fn trim_mod(v: &mut Vec<u64>) {
    while v.last() == Some(&0) {
        v.pop();
    }
}

/// Computes the monic GCD of two nonzero polynomials in `F_p[x]`.
fn gcd_mod(mut a: Vec<u64>, mut b: Vec<u64>, p: u64) -> Vec<u64> {
    trim_mod(&mut a);
    trim_mod(&mut b);
    if a.len() < b.len() {
        std::mem::swap(&mut a, &mut b);
    }
    while !b.is_empty() {
        let db = b.len() - 1;
        if db == 0 {
            return vec![1];
        }
        let inv_lcb = mod_inv(b[db], p);
        while a.len() >= b.len() {
            let da = a.len() - 1;
            let lead = a.pop().unwrap();
            if lead == 0 {
                continue;
            }
            let factor = mul_mod(lead, inv_lcb, p);
            let shift = da - db;
            for j in 0..db {
                let bj = b[j];
                if bj != 0 {
                    let sub = mul_mod(factor, bj, p);
                    let cur = a[shift + j];
                    a[shift + j] = if cur >= sub { cur - sub } else { cur + p - sub };
                }
            }
        }
        trim_mod(&mut a);
        std::mem::swap(&mut a, &mut b);
    }
    if a.is_empty() {
        return a;
    }
    let inv_lc = mod_inv(*a.last().unwrap(), p);
    for c in &mut a {
        *c = mul_mod(*c, inv_lc, p);
    }
    a
}

fn lift_crt_primitive(crt_coeffs: &[Int], modulus: &Int) -> Poly {
    let half = (modulus >> 1u32).complete();
    let lifted: Vec<Int> = crt_coeffs
        .iter()
        .map(|c| {
            if *c > half {
                (c - modulus).complete()
            } else {
                c.clone()
            }
        })
        .collect();
    Poly::from_coeffs(lifted).primitive_part()
}

/// Brown's modular CRT GCD for primitive polynomials `a, b` with positive leading coeffs
/// and `deg(a) >= deg(b) >= 1`. Certifies exactness via `div_exact` (or deg-0 coprimality).
fn gcd_primitive_modular(a: &Poly, b: &Poly) -> Poly {
    let lca = a.leading_coeff().unwrap();
    let lcb = b.leading_coeff().unwrap();
    let gamma = int::gcd(lca, lcb);

    let mut primes = PrimeGen::new();
    let mut tmp = int::zero();
    let mut curr_deg: Option<usize> = None;
    let mut modulus = int::one();
    let mut crt_coeffs: Vec<Int> = Vec::new();
    let mut prev_cand: Option<Poly> = None;

    loop {
        let p = loop {
            let p = primes.next();
            if int_mod_u64(lca, p, &mut tmp) != 0 && int_mod_u64(lcb, p, &mut tmp) != 0 {
                break p;
            }
        };

        let ap = reduce_poly_mod(a, p, &mut tmp);
        let bp = reduce_poly_mod(b, p, &mut tmp);
        let mut gp = gcd_mod(ap, bp, p);
        let gp_deg = gp.len() - 1;

        // Coprime mod a good prime => guaranteed coprime over Z[x].
        if gp_deg == 0 {
            return Poly::one();
        }

        // Scale monic gp by gamma mod p so its leading coeff aligns across primes.
        let gamma_mod = int_mod_u64(&gamma, p, &mut tmp);
        for c in &mut gp {
            *c = mul_mod(*c, gamma_mod, p);
        }

        match curr_deg {
            None => {
                curr_deg = Some(gp_deg);
                modulus = Int::from(p);
                crt_coeffs = gp.into_iter().map(Int::from).collect();
                let cand = lift_crt_primitive(&crt_coeffs, &modulus);
                if cand.degree() == curr_deg
                    && a.div_exact(&cand).is_some()
                    && b.div_exact(&cand).is_some()
                {
                    return cand;
                }
                prev_cand = Some(cand);
            }
            Some(d) if gp_deg < d => {
                // Previous primes were unlucky; restart with the smaller degree.
                curr_deg = Some(gp_deg);
                modulus = Int::from(p);
                crt_coeffs = gp.into_iter().map(Int::from).collect();
                let cand = lift_crt_primitive(&crt_coeffs, &modulus);
                if cand.degree() == curr_deg
                    && a.div_exact(&cand).is_some()
                    && b.div_exact(&cand).is_some()
                {
                    return cand;
                }
                prev_cand = Some(cand);
            }
            Some(d) if gp_deg > d => {
                // Current prime is unlucky; skip it.
                continue;
            }
            Some(_) => {
                let m_mod_p = int_mod_u64(&modulus, p, &mut tmp);
                let inv_m = mod_inv(m_mod_p, p);
                for (c, r) in crt_coeffs.iter_mut().zip(gp) {
                    let c_mod_p = int_mod_u64(c, p, &mut tmp);
                    let diff = if r >= c_mod_p {
                        r - c_mod_p
                    } else {
                        r + p - c_mod_p
                    };
                    let t = mul_mod(diff, inv_m, p);
                    if t != 0 {
                        *c += &modulus * t;
                    }
                }
                modulus *= p;

                let cand = lift_crt_primitive(&crt_coeffs, &modulus);
                if prev_cand.as_ref() == Some(&cand)
                    && cand.degree() == curr_deg
                    && a.div_exact(&cand).is_some()
                    && b.div_exact(&cand).is_some()
                {
                    return cand;
                }
                prev_cand = Some(cand);
            }
        }
    }
}

impl Poly {
    pub fn gcd(f: &Self, g: &Self) -> Self {
        let normalize_sign = |p: &Self| {
            if *p.leading_coeff().unwrap() < 0 {
                -p
            } else {
                p.clone()
            }
        };

        match (f.degree(), g.degree()) {
            (Some(_), Some(_)) => {}
            (Some(_), None) => return normalize_sign(f),
            (None, Some(_)) => return normalize_sign(g),
            (None, None) => return Self::zero(),
        }

        let c = int::gcd(&f.content(), &g.content());
        Self::gcd_primitive(f, g).scalar_mul(&c)
    }

    pub(crate) fn gcd_primitive(f: &Self, g: &Self) -> Self {
        debug_assert!(!f.is_zero() && !g.is_zero());
        if f == g {
            return f.primitive_part();
        }
        let mut a = f.primitive_part();
        let mut b = g.primitive_part();
        if a.degree().unwrap() < b.degree().unwrap() {
            std::mem::swap(&mut a, &mut b);
        }
        let db = b.degree().unwrap();
        if db == 0 {
            return Self::one();
        }
        if db >= 3 {
            return gcd_primitive_modular(&a, &b);
        }
        Self::gcd_primitive_backend(a, b)
    }

    // Assumes deg a >= deg b and primitive and posotive leading coefficient
    pub(crate) fn gcd_primitive_backend(mut a: Self, mut b: Self) -> Self {
        let mut g = int::one();
        let mut h = int::one();
        loop {
            let delta: u32 = (a.degree().unwrap() - b.degree().unwrap()) as u32;
            if b.degree().unwrap() == 0 {
                return Self::one();
            }
            let r = a.pseudo_rem(&b);
            if r.is_zero() {
                return b.primitive_part();
            }
            if r.degree().unwrap() == 0 {
                return Self::one();
            }
            a = b;
            b = r.scalar_div_exact_unchecked(&(int::power(&h, delta) * &g));
            g = a.leading_coeff().unwrap().clone();
            match delta {
                0 => {}
                1 => h = g.clone(),
                _ => {
                    h = int::div_exact_unchecked(&int::power(&g, delta), &int::power(&h, delta - 1))
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::int::Int;
    use rand::rngs::StdRng;
    use rand::{RngExt, SeedableRng};

    fn normalize_sign(p: &Poly) -> Poly {
        if p.leading_sign() < 0 { -p } else { p.clone() }
    }

    /// Independent naive primitive PRS GCD used as a differential oracle against subresultant PRS.
    fn primitive_prs_gcd(f: &Poly, g: &Poly) -> Poly {
        match (f.is_zero(), g.is_zero()) {
            (true, true) => return Poly::zero(),
            (false, true) => return normalize_sign(f),
            (true, false) => return normalize_sign(g),
            (false, false) => {}
        }

        let content_gcd = int::gcd(&f.content(), &g.content());
        let (mut a, mut b) = (f.primitive_part(), g.primitive_part());
        if a.degree().unwrap() < b.degree().unwrap() {
            std::mem::swap(&mut a, &mut b);
        }

        while !b.is_zero() {
            if b.degree().unwrap() == 0 {
                return Poly::constant(content_gcd);
            }
            let r = a.pseudo_rem(&b);
            a = b;
            b = r.primitive_part();
        }
        a.primitive_part().scalar_mul(&content_gcd)
    }

    fn assert_valid_gcd(f: &Poly, g: &Poly, d: &Poly) {
        if f.is_zero() && g.is_zero() {
            assert!(d.is_zero());
            return;
        }
        assert_eq!(d.leading_sign(), 1, "gcd leading coeff must be positive");
        let cf = f
            .div_exact(d)
            .expect("gcd must divide first argument exactly");
        let cg = g
            .div_exact(d)
            .expect("gcd must divide second argument exactly");
        assert_eq!(
            primitive_prs_gcd(&cf, &cg),
            Poly::one(),
            "cofactors after dividing by gcd must be coprime"
        );
    }

    fn x_pow_minus_one(n: usize) -> Poly {
        assert!(n >= 1);
        let mut coeffs = vec![0i64; n + 1];
        coeffs[0] = -1;
        coeffs[n] = 1;
        Poly::from_i64s(&coeffs)
    }

    fn random_poly(rng: &mut StdRng, max_deg: usize, bound: i64, zero_pct: u8) -> Poly {
        let len = rng.random_range(0..=max_deg + 1);
        let mut coeffs = Vec::with_capacity(len);
        for _ in 0..len {
            if rng.random_range(0..100u8) < zero_pct {
                coeffs.push(0);
            } else {
                coeffs.push(rng.random_range(-bound..=bound));
            }
        }
        Poly::from_i64s(&coeffs)
    }

    fn random_nonzero_poly(rng: &mut StdRng, max_deg: usize, bound: i64, zero_pct: u8) -> Poly {
        loop {
            let p = random_poly(rng, max_deg, bound, zero_pct);
            if !p.is_zero() {
                return p;
            }
        }
    }

    #[test]
    fn gcd_zero_and_constant_cases() {
        assert_eq!(Poly::gcd(&Poly::zero(), &Poly::zero()), Poly::zero());

        let pos = Poly::from_i64s(&[-6, 12, 18]);
        let neg = -&pos;
        assert_eq!(Poly::gcd(&pos, &Poly::zero()), pos);
        assert_eq!(Poly::gcd(&Poly::zero(), &pos), pos);
        assert_eq!(Poly::gcd(&neg, &Poly::zero()), pos);
        assert_eq!(Poly::gcd(&Poly::zero(), &neg), pos);

        // Zero with constants
        assert_eq!(
            Poly::gcd(&Poly::constant(-15), &Poly::zero()),
            Poly::constant(15)
        );
        assert_eq!(
            Poly::gcd(&Poly::zero(), &Poly::constant(15)),
            Poly::constant(15)
        );

        // Constant with constant
        assert_eq!(
            Poly::gcd(&Poly::constant(12), &Poly::constant(18)),
            Poly::constant(6)
        );
        assert_eq!(
            Poly::gcd(&Poly::constant(-12), &Poly::constant(18)),
            Poly::constant(6)
        );
        assert_eq!(
            Poly::gcd(&Poly::constant(12), &Poly::constant(-18)),
            Poly::constant(6)
        );
        assert_eq!(
            Poly::gcd(&Poly::constant(-12), &Poly::constant(-18)),
            Poly::constant(6)
        );
        assert_eq!(
            Poly::gcd(&Poly::constant(7), &Poly::constant(-11)),
            Poly::one()
        );

        // Constant with non-constant polynomial
        assert_eq!(Poly::gcd(&Poly::constant(15), &pos), Poly::constant(3));
        assert_eq!(Poly::gcd(&pos, &Poly::constant(-15)), Poly::constant(3));
        assert_eq!(Poly::gcd(&Poly::constant(-7), &neg), Poly::one());
        assert_eq!(Poly::gcd(&Poly::constant(12), &neg), Poly::constant(6));
    }

    #[test]
    fn gcd_sign_symmetry_self_and_content() {
        let common = Poly::from_i64s(&[3, 2]); // 2x + 3
        let a = Poly::from_i64s(&[-1, 1]); // x - 1
        let b = Poly::from_i64s(&[2, 1]); // x + 2

        let f = (&common * &a).scalar_mul(&Int::from(-12));
        let g = (&common * &b).scalar_mul(&Int::from(18));
        let expected = common.scalar_mul(&Int::from(6));

        // Sign invariance and commutativity
        for (p, q) in [
            (f.clone(), g.clone()),
            (-&f, g.clone()),
            (f.clone(), -&g),
            (-&f, -&g),
            (g.clone(), f.clone()),
            (-&g, -&f),
        ] {
            assert_eq!(Poly::gcd(&p, &q), expected);
        }

        // Self-gcd preserves content and normalizes leading sign
        assert_eq!(Poly::gcd(&f, &f), normalize_sign(&f));
        assert_eq!(Poly::gcd(&f, &-&f), normalize_sign(&f));

        // Multiple of a polynomial
        assert_eq!(Poly::gcd(&f, &(&f * &b)), normalize_sign(&f));

        // Coprime over Q[x] but sharing integer content
        let p1 = Poly::from_i64s(&[6, 6]); // 6(x + 1)
        let p2 = Poly::from_i64s(&[20, 10]); // 10(x + 2)
        assert_eq!(Poly::gcd(&p1, &p2), Poly::constant(2));
    }

    #[test]
    fn gcd_cyclotomic_x_pow_minus_one() {
        let pairs = [
            (1, 1),
            (6, 4),
            (12, 8),
            (15, 10),
            (14, 21),
            (9, 12),
            (16, 12),
            (11, 7),
            (18, 12),
            (20, 15),
        ];

        for (m, n) in pairs {
            let f = x_pow_minus_one(m);
            let g = x_pow_minus_one(n);
            let k = int::gcd(&Int::from(m), &Int::from(n)).to_usize().unwrap();
            let expected = x_pow_minus_one(k);

            assert_eq!(Poly::gcd(&f, &g), expected);
            assert_eq!(Poly::gcd(&g, &f), expected);
            assert_eq!(
                Poly::gcd(&f.scalar_mul(&Int::from(-6)), &g.scalar_mul(&Int::from(10))),
                expected.scalar_mul(&Int::from(2))
            );
        }
    }

    #[test]
    fn gcd_knuth_subresultant_prs_stress_cases() {
        // Knuth TAOCP Vol 2, Section 4.6.1 classic non-normal PRS example
        // (triggers delta = 2 jumps and severe coefficient swell in naive PRS)
        let u = Poly::from_i64s(&[-5, 2, 8, -3, -3, 0, 1, 0, 1]);
        let v = Poly::from_i64s(&[21, -9, -4, 0, 5, 0, 3]);
        assert_eq!(Poly::gcd(&u, &v), Poly::one());
        assert_eq!(Poly::gcd(&v, &u), Poly::one());

        // Multiply both by a nontrivial non-monic common factor
        let d = Poly::from_i64s(&[5, -3, 0, 2]); // 2x^3 - 3x + 5
        let ud = &u * &d;
        let vd = &v * &d;
        assert_eq!(Poly::gcd(&ud, &vd), d);
        assert_eq!(Poly::gcd(&vd, &ud), d);
        assert_valid_gcd(&ud, &vd, &d);

        // With negative non-primitive common factor
        let d2 = Poly::from_i64s(&[-4, 10, -6]); // -6x^2 + 10x - 4 = -2(3x^2 - 5x + 2)
        let ud2 = &u * &d2;
        let vd2 = &v * &d2;
        assert_eq!(Poly::gcd(&ud2, &vd2), -&d2);
    }

    #[test]
    fn gcd_equal_degree_and_large_degree_drops() {
        // Equal-degree inputs whose top 3 terms cancel in step 1 (delta_0 = 0, then delta_1 = 3),
        // followed by multiple PRS steps before terminating at a nontrivial factor.
        let base_a = Poly::from_i64s(&[7, 5, 3, 2, 4, 2]); // 2x^5 + 4x^4 + 2x^3 + 3x^2 + 5x + 7
        let base_b = Poly::from_i64s(&[11, 2, 1, 3, 6, 3]); // 3x^5 + 6x^4 + 3x^3 + x^2 + 2x + 11
        assert_eq!(Poly::gcd(&base_a, &base_b), Poly::one());

        let common = Poly::from_i64s(&[3, -1, 2]); // 2x^2 - x + 3
        let fa = &base_a * &common;
        let fb = &base_b * &common;
        assert_eq!(Poly::gcd(&fa, &fb), common);
        assert_eq!(Poly::gcd(&fb, &fa), common);
        assert_valid_gcd(&fa, &fb, &common);

        // Another equal-degree drop: delta_0 = 0, delta_1 = 2, followed by another drop
        let c1 = Poly::from_i64s(&[1, -2, 3, 4, 5, 2, 3]); // deg 6
        let c2 = Poly::from_i64s(&[5, 7, -1, 2, 10, 4, 6]); // deg 6, top 3 terms = 2 * top 3 of c1
        let d_ref = primitive_prs_gcd(&c1, &c2);
        assert_eq!(Poly::gcd(&c1, &c2), d_ref);
        assert_eq!(
            Poly::gcd(&(&c1 * &common), &(&c2 * &common)),
            &d_ref * &common
        );

        // High-degree asymmetric jump: deg 9 vs deg 4 where remainder jumps down by >= 3
        let hi = Poly::from_i64s(&[2, -1, 0, 0, 0, 3, 0, 0, 0, 2]);
        let lo = Poly::from_i64s(&[1, 0, -2, 0, 3]);
        let d_hl = primitive_prs_gcd(&hi, &lo);
        assert_eq!(Poly::gcd(&hi, &lo), d_hl);
        assert_eq!(
            Poly::gcd(&(&hi * &common), &(&lo * &common)),
            &d_hl * &common
        );
    }

    #[test]
    fn gcd_sparse_power_substitution_multi_step_large_delta() {
        // Substituting y = x^k forces every PRS step to have delta a multiple of k (>= 3),
        // exercising `g^delta / h^(delta - 1)` repeatedly with nontrivial (including negative) h.
        let subst = |p: &Poly, k: usize| -> Poly {
            if p.is_zero() {
                return Poly::zero();
            }
            let d = p.degree().unwrap();
            let mut coeffs = vec![int::zero(); d * k + 1];
            for (i, c) in p.coeffs().iter().enumerate() {
                coeffs[i * k] = c.clone();
            }
            Poly::from_coeffs(coeffs)
        };

        let p = Poly::from_i64s(&[3, -2, 5, -4, 2]); // deg 4
        let q = Poly::from_i64s(&[-5, 3, -2, 3]); // deg 3
        let d = Poly::from_i64s(&[-1, 2, 3]); // deg 2 common factor

        let pd = &p * &d;
        let qd = &q * &d;
        let base_gcd = Poly::gcd(&pd, &qd);
        assert_eq!(base_gcd, d);

        for k in [2usize, 3, 4] {
            let pk = subst(&p, k);
            let qk = subst(&q, k);
            assert_eq!(Poly::gcd(&pk, &qk), Poly::one());

            let pdk = subst(&pd, k);
            let qdk = subst(&qd, k);
            let expected = subst(&base_gcd, k);
            assert_eq!(Poly::gcd(&pdk, &qdk), expected);
            assert_valid_gcd(&pdk, &qdk, &expected);
        }
    }

    #[test]
    fn gcd_primitive_and_backend_direct() {
        let common = Poly::from_i64s(&[-2, 1, 3]); // 3x^2 + x - 2
        let f = (&common * &Poly::from_i64s(&[1, 2])).scalar_mul(&Int::from(-6));
        let g = (&common * &Poly::from_i64s(&[-3, 1, 4])).scalar_mul(&Int::from(10));

        // gcd_primitive strips contents and handles both degree orders
        assert_eq!(Poly::gcd_primitive(&f, &g), common);
        assert_eq!(Poly::gcd_primitive(&g, &f), common);
        assert_eq!(Poly::gcd_primitive(&f, &f), f.primitive_part());

        // gcd_primitive_backend direct edge cases
        let a = Poly::from_i64s(&[1, 0, 2, 3]);
        assert_eq!(
            Poly::gcd_primitive_backend(a.clone(), Poly::one()),
            Poly::one()
        );
        assert_eq!(
            Poly::gcd_primitive_backend(Poly::one(), Poly::one()),
            Poly::one()
        );
        // Exact divisor on first iteration (r == 0)
        assert_eq!(
            Poly::gcd_primitive_backend(&common * &Poly::from_i64s(&[1, 2]), common.clone()),
            common
        );
        // Constant nonzero remainder on first iteration (deg(r) == 0)
        assert_eq!(
            Poly::gcd_primitive_backend(Poly::from_i64s(&[2, 1, 1]), Poly::from_i64s(&[1, 1, 1])),
            Poly::one()
        );
    }

    #[test]
    fn gcd_large_bigint_coefficients() {
        let big = (Int::from(1) << 110u32) + Int::from(7);
        let common = Poly::from_coeffs([big.clone(), Int::from(-5), Int::from(&big * 2) + 1]);
        let a = Poly::from_coeffs([Int::from(3), big.clone(), Int::from(2)]);
        let b = Poly::from_coeffs([
            Int::from(-11),
            Int::from(4),
            Int::from(&big - 3),
            Int::from(5),
        ]);

        let f = &common * &a;
        let g = &common * &b;
        let d = Poly::gcd(&f, &g);

        assert_eq!(d, primitive_prs_gcd(&f, &g));
        assert_valid_gcd(&f, &g, &d);
        assert!(d.div_exact(&common).is_some());
    }

    #[test]
    fn gcd_differential_and_algebraic_laws_randomized() {
        let mut rng = StdRng::seed_from_u64(0x6CD_0001);

        // 1. Random general pairs
        for _ in 0..100 {
            let f = random_poly(&mut rng, 8, 15, 35);
            let g = random_poly(&mut rng, 8, 15, 35);
            let d = Poly::gcd(&f, &g);
            assert_eq!(d, primitive_prs_gcd(&f, &g));
            assert_eq!(d, Poly::gcd(&g, &f));
            assert_valid_gcd(&f, &g, &d);
        }

        // 2. Pairs with nontrivial constructed common factor + arbitrary contents/signs + shift invariance
        for _ in 0..100 {
            let common = random_nonzero_poly(&mut rng, 4, 12, 30);
            let a = random_nonzero_poly(&mut rng, 5, 12, 35);
            let b = random_nonzero_poly(&mut rng, 5, 12, 35);
            let f = &common * &a;
            let g = &common * &b;

            let d = Poly::gcd(&f, &g);
            assert_eq!(d, primitive_prs_gcd(&f, &g));
            assert_eq!(d, Poly::gcd(&g, &f));
            assert_valid_gcd(&f, &g, &d);
            assert_eq!(d, &normalize_sign(&common) * &Poly::gcd(&a, &b));

            // Euclidean shift invariance: gcd(f, g) == gcd(f - q * g, g)
            let q = random_poly(&mut rng, 3, 8, 30);
            let shifted = &f - &(&q * &g);
            assert_eq!(Poly::gcd(&shifted, &g), d);
        }

        // 3. Equal-degree pairs with intentionally cancelled top terms (stresses delta=0 -> delta>=2)
        for _ in 0..50 {
            let common = random_nonzero_poly(&mut rng, 3, 8, 25);
            let shared_top = random_nonzero_poly(&mut rng, 5, 8, 20);
            let low_a = random_poly(&mut rng, 2, 10, 25);
            let low_b = random_poly(&mut rng, 2, 10, 25);
            let ka = Int::from(rng.random_range(1..=5));
            let kb = Int::from(rng.random_range(1..=5));
            // Use Sub to ensure trimmed result even if low terms match degree of shared_top
            let a = &shared_top.scalar_mul(&ka) - &low_a;
            let b = &shared_top.scalar_mul(&kb) - &low_b;
            let f = &a * &common;
            let g = &b * &common;

            let d = Poly::gcd(&f, &g);
            assert_eq!(d, primitive_prs_gcd(&f, &g));
            assert_valid_gcd(&f, &g, &d);
        }

        // 4. Associativity: gcd(gcd(a, b), c) == gcd(a, gcd(b, c))
        for _ in 0..50 {
            let common = random_nonzero_poly(&mut rng, 2, 8, 25);
            let a = &common * &random_poly(&mut rng, 4, 10, 35);
            let b = &common * &random_poly(&mut rng, 4, 10, 35);
            let c = &common * &random_poly(&mut rng, 4, 10, 35);
            assert_eq!(
                Poly::gcd(&Poly::gcd(&a, &b), &c),
                Poly::gcd(&a, &Poly::gcd(&b, &c))
            );
        }
    }
}
