use crate::int::{self, Int};

use super::Poly;

impl Poly {
    pub fn content(&self) -> Int {
        let mut g = int::zero();
        for c in &self.coeffs {
            if c.is_zero() {
                continue;
            }
            g = int::gcd(&g, c);
            if int::is_one(&g) {
                break;
            }
        }
        g
    }

    /// Divides `self` by its positive integer content, preserving all coefficient signs.
    /// Returns `Poly::zero()` for the zero polynomial.
    pub fn div_content(&self) -> Self {
        if self.is_zero() {
            return Self::zero();
        }
        if self.coeffs.len() == 1 {
            return Self::constant(self.leading_sign());
        }
        let g = self.content();
        if int::is_one(&g) {
            return self.clone();
        }
        self.scalar_div_exact_unchecked(&g)
    }

    pub fn primitive_part(&self) -> Self {
        let mut p = self.div_content();
        if p.leading_sign() < 0 {
            p.neg_in_place();
        }
        p
    }

    //Grade school algorithm, to be updated later
    pub fn div_exact(&self, other: &Self) -> Option<Self> {
        if other.is_zero() {
            return None;
        }
        if self.is_zero() {
            return Some(Self::zero());
        }
        let da = self.degree().unwrap();
        let db = other.degree().unwrap();
        if da < db {
            return None;
        }
        let lcb = other.leading_coeff().unwrap();
        let mut rem = self.coeffs.clone();
        let q_len = da - db + 1;
        let mut q = vec![int::zero(); q_len];

        for i in (0..q_len).rev() {
            let lead = std::mem::take(&mut rem[i + db]);
            if lead.is_zero() {
                continue;
            }
            let qi = int::div_exact(&lead, lcb)?;
            for j in 0..db {
                if !other.coeffs[j].is_zero() {
                    rem[i + j] -= &qi * &other.coeffs[j];
                }
            }
            q[i] = qi;
        }

        if rem[..db].iter().any(|c| !c.is_zero()) {
            return None;
        }
        Some(Self { coeffs: q })
    }

    pub fn pseudo_div_rem(&self, other: &Self) -> (Self, Self) {
        self.pseudo_div_internal::<true>(other)
    }

    pub fn pseudo_rem(&self, other: &Self) -> Self {
        self.pseudo_div_internal::<false>(other).1
    }

    fn pseudo_div_internal<const COMPUTE_Q: bool>(&self, other: &Self) -> (Self, Self) {
        assert!(!other.is_zero(), "pseudo division by zero");
        let (Some(m), Some(n)) = (self.degree(), other.degree()) else {
            return (Self::zero(), self.clone());
        };
        if m < n {
            return (Self::zero(), self.clone());
        }
        let l = other.leading_coeff().unwrap();
        let mut r = self.clone();
        let d = m - n;
        let mut q: Vec<int::Int>;
        if COMPUTE_Q {
            q = vec![int::zero(); d + 1];
        } else {
            q = vec![int::zero(); 1];
        }
        for k in (0..=d).rev() {
            if COMPUTE_Q {
                q[k] = r.coeffs.pop().unwrap();
            } else {
                q[0] = r.coeffs.pop().unwrap();
            }
            for j in 0..n + k {
                r.coeffs[j] *= l;
            }
            for j in 0..n {
                if COMPUTE_Q {
                    r.coeffs[j + k] -= &q[k] * &other.coeffs[j];
                } else {
                    r.coeffs[j + k] -= &q[0] * &other.coeffs[j];
                }
            }
        }
        if COMPUTE_Q {
            let mut l_pow = int::one();
            for coeff in &mut q[1..] {
                l_pow *= l;
                *coeff *= &l_pow;
            }
        }
        r.trim();
        (Self { coeffs: q }, r)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalization_and_basic_ops() {
        let p = Poly::from_i64s(&[1, -2, 3, 0, 0]);
        assert_eq!(p.degree(), Some(2));
        assert_eq!(p.to_string(), "3x^2 - 2x + 1");

        let zero = &p - &p;
        assert!(zero.is_zero());
        assert_eq!(zero.degree(), None);
        assert_eq!(zero.to_string(), "0");

        // d/dx (3x^2 - 2x + 1) = 6x - 2
        assert_eq!(p.derivative(), Poly::from_i64s(&[-2, 6]));
        // p(3) = 27 - 6 + 1 = 22
        assert_eq!(p.eval(&Int::from(3)), 22);
    }

    #[test]
    fn content_and_primitive_part() {
        let p = Poly::from_i64s(&[12, -18, -6]);
        assert_eq!(p.content(), 6);
        assert_eq!(p.div_content(), Poly::from_i64s(&[2, -3, -1]));
        assert_eq!(p.primitive_part(), Poly::from_i64s(&[-2, 3, 1]));
        assert_eq!(Poly::zero().content(), 0);
        assert!(Poly::zero().div_content().is_zero());
        assert!(Poly::zero().primitive_part().is_zero());
        assert_eq!(Poly::constant(42).div_content(), Poly::one());
        assert_eq!(Poly::constant(-42).div_content(), Poly::constant(-1));
    }

    #[test]
    fn exact_division_cases() {
        let a = Poly::from_i64s(&[1, -1]); // -x + 1
        let b = Poly::from_i64s(&[2, 3, 5]); // 5x^2 + 3x + 2
        let prod = &a * &b;

        assert_eq!(prod.div_exact(&a), Some(b.clone()));
        assert_eq!(prod.div_exact(&b), Some(a.clone()));
        assert_eq!((&prod + &Poly::one()).div_exact(&a), None);
        assert_eq!(b.div_exact(&Poly::zero()), None);
        assert_eq!(
            Poly::from_i64s(&[4, 6, 10]).div_exact(&Poly::constant(2)),
            Some(b)
        );
    }

    #[test]
    fn pseudo_division_exact_identity_including_vanishing_step() {
        let cases = [
            // Standard dense case
            (Poly::from_i64s(&[5, 3, 2]), Poly::from_i64s(&[1, 3])),
            // Intermediate leading term vanishes: x^3 + 1 divided by 2x^2 + 2
            (Poly::from_i64s(&[1, 0, 0, 1]), Poly::from_i64s(&[2, 0, 2])),
            // Negative leading coefficient on divisor
            (
                Poly::from_i64s(&[-7, 2, 0, 5, -3]),
                Poly::from_i64s(&[1, -4, -2]),
            ),
            // Constant divisor
            (Poly::from_i64s(&[1, 1]), Poly::from_i64s(&[2])),
        ];

        for (a, b) in cases {
            let (q, r) = a.pseudo_div_rem(&b);
            assert_eq!(r, a.pseudo_rem(&b));

            let delta = (a.degree().unwrap() - b.degree().unwrap()) as u32;
            let scale = int::power(b.leading_coeff().unwrap(), delta + 1);
            assert_eq!(a.scalar_mul(&scale), &(&q * &b) + &r);

            if !r.is_zero() {
                assert!(r.degree().unwrap() < b.degree().unwrap());
            }
        }
    }

    use rand::rngs::StdRng;
    use rand::{RngExt, SeedableRng};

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
    fn content_edge_cases_and_scaling() {
        assert_eq!(Poly::zero().content(), 0);
        assert_eq!(Poly::one().content(), 1);
        assert_eq!(Poly::constant(-1).content(), 1);
        assert_eq!(Poly::constant(42).content(), 42);
        assert_eq!(Poly::constant(-42).content(), 42);

        // Sparse polynomial with internal zeros and negative coefficients
        let sparse = Poly::from_i64s(&[0, -24, 0, 0, 36, 0, -60]);
        assert_eq!(sparse.content(), 12);
        assert_eq!((-&sparse).content(), 12);

        // Early break when gcd reaches 1
        let unit_content = Poly::from_i64s(&[6, 10, 15, 30]);
        assert_eq!(unit_content.content(), 1);

        // Scaling law: content(k * p) == |k| * content(p)
        let p = Poly::from_i64s(&[-9, 0, 15, -6]);
        for k in [0, 1, -1, 5, -14] {
            let k_int = Int::from(k);
            assert_eq!(p.scalar_mul(&k_int).content(), k_int.abs() * p.content());
        }

        // Large arbitrary-precision coefficients (> 128 bits)
        let big_g = (Int::from(1) << 140u32) + Int::from(17);
        let big_p = Poly::from_coeffs([
            Int::from(0),
            Int::from(&big_g * -6),
            Int::from(&big_g * 10),
            Int::from(&big_g * 15),
        ]);
        assert_eq!(big_p.content(), big_g);
    }

    #[test]
    fn primitive_part_invariants_and_gauss_lemma() {
        assert!(Poly::zero().primitive_part().is_zero());
        assert_eq!(Poly::constant(1).primitive_part(), Poly::one());
        assert_eq!(Poly::constant(-1).primitive_part(), Poly::one());
        assert_eq!(Poly::constant(27).primitive_part(), Poly::one());
        assert_eq!(Poly::constant(-27).primitive_part(), Poly::one());

        // Already primitive with positive or negative leading coefficient
        let pos_prim = Poly::from_i64s(&[-5, 2, 3]);
        assert_eq!(pos_prim.primitive_part(), pos_prim);
        let neg_prim = -&pos_prim;
        assert_eq!(neg_prim.primitive_part(), pos_prim);

        // Deterministic randomized verification of reconstruction, idempotence, and Gauss's lemma
        let mut rng = StdRng::seed_from_u64(0xD17_0001);
        for _ in 0..150 {
            let p = random_nonzero_poly(&mut rng, 7, 30, 30);
            let q = random_nonzero_poly(&mut rng, 7, 30, 30);

            let pp = p.primitive_part();
            assert_eq!(pp.content(), 1);
            assert_eq!(pp.leading_sign(), 1);
            assert_eq!(pp.degree(), p.degree());
            assert_eq!(pp.primitive_part(), pp);
            assert_eq!((-&p).primitive_part(), pp);
            assert_eq!(pp.scalar_mul(&(p.content() * p.leading_sign())), p);

            let k = rng.random_range(1..=12);
            let sign = if rng.random_bool(0.5) { 1 } else { -1 };
            assert_eq!(p.scalar_mul(&Int::from(k * sign)).primitive_part(), pp);

            // Gauss's lemma: cont(p * q) == cont(p) * cont(q) and pp(p * q) == pp(p) * pp(q)
            let prod = &p * &q;
            assert_eq!(prod.content(), p.content() * q.content());
            assert_eq!(prod.primitive_part(), &pp * &q.primitive_part());
        }
    }

    #[test]
    fn div_exact_edge_cases_and_inexact_in_z() {
        let p = Poly::from_i64s(&[-3, 2, -5, 4]);

        // Zero handling
        assert_eq!(Poly::zero().div_exact(&Poly::zero()), None);
        assert_eq!(p.div_exact(&Poly::zero()), None);
        assert_eq!(Poly::zero().div_exact(&Poly::one()), Some(Poly::zero()));
        assert_eq!(Poly::zero().div_exact(&p), Some(Poly::zero()));

        // Degree comparisons
        assert_eq!(Poly::constant(5).div_exact(&Poly::x()), None);
        assert_eq!(
            Poly::from_i64s(&[1, 2]).div_exact(&Poly::from_i64s(&[1, 2, 1])),
            None
        );

        // Units and self-division
        assert_eq!(p.div_exact(&Poly::one()), Some(p.clone()));
        assert_eq!(p.div_exact(&Poly::constant(-1)), Some(-&p));
        assert_eq!(p.div_exact(&p), Some(Poly::one()));
        assert_eq!((-&p).div_exact(&p), Some(Poly::constant(-1)));

        // Constant divisors match scalar_div_exact
        let scaled = p.scalar_mul(&Int::from(-6));
        assert_eq!(scaled.div_exact(&Poly::constant(-6)), Some(p.clone()));
        assert_eq!(
            scaled.div_exact(&Poly::constant(3)),
            Some(p.scalar_mul(&Int::from(-2)))
        );
        assert_eq!(p.div_exact(&Poly::constant(2)), None);

        // Divisible over Q[x], but NOT over Z[x] (leading coeff fails to divide)
        assert_eq!(
            Poly::from_i64s(&[-1, 0, 1]).div_exact(&Poly::from_i64s(&[-2, 2])),
            None
        );
        // Leading coeff divides cleanly, but intermediate quotient coeff is non-integer:
        // (2x^2 + x - 1) / (2x - 2): first term x leaves 3x - 1, and 2 does not divide 3
        assert_eq!(
            Poly::from_i64s(&[-1, 1, 2]).div_exact(&Poly::from_i64s(&[-2, 2])),
            None
        );

        // All quotient steps divide cleanly, but nonzero remainder remains
        assert_eq!(
            Poly::from_i64s(&[1, 0, 0, 1]).div_exact(&Poly::from_i64s(&[-1, 1])),
            None
        );
        assert_eq!(
            Poly::from_i64s(&[5, 3, 2, 1]).div_exact(&Poly::from_i64s(&[1, 0, 1])),
            None
        );

        // Sparse exact divisions (exercise skipping zero terms)
        // (x^10 - 1) / (x - 1) = 1 + x + ... + x^9
        let x10_minus_1 = Poly::from_i64s(&[-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]);
        let ones_10 = Poly::from_i64s(&[1; 10]);
        assert_eq!(
            x10_minus_1.div_exact(&Poly::from_i64s(&[-1, 1])),
            Some(ones_10)
        );

        // (x^12 - 1) / (x^4 - 1) = 1 + x^4 + x^8
        let x12_minus_1 = Poly::from_i64s(&[-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]);
        let x4_minus_1 = Poly::from_i64s(&[-1, 0, 0, 0, 1]);
        assert_eq!(
            x12_minus_1.div_exact(&x4_minus_1),
            Some(Poly::from_i64s(&[1, 0, 0, 0, 1, 0, 0, 0, 1]))
        );

        // (x^9 + 1) / (x^3 + 1) = 1 - x^3 + x^6
        let x9_plus_1 = Poly::from_i64s(&[1, 0, 0, 0, 0, 0, 0, 0, 0, 1]);
        let x3_plus_1 = Poly::from_i64s(&[1, 0, 0, 1]);
        assert_eq!(
            x9_plus_1.div_exact(&x3_plus_1),
            Some(Poly::from_i64s(&[1, 0, 0, -1, 0, 0, 1]))
        );

        // Large arbitrary-precision coefficients (> 128 bits)
        let big = (Int::from(1) << 150u32) - Int::from(12345);
        let big_a = Poly::from_coeffs([big.clone(), Int::from(-3), Int::from(&big * 2)]);
        let big_b = Poly::from_coeffs([Int::from(-7), big.clone(), Int::from(-1)]);
        let big_prod = &big_a * &big_b;
        assert_eq!(big_prod.div_exact(&big_a), Some(big_b.clone()));
        assert_eq!(big_prod.div_exact(&big_b), Some(big_a));
    }

    #[test]
    fn div_exact_randomized_roundtrip() {
        let mut rng = StdRng::seed_from_u64(0xD17_0002);
        for _ in 0..200 {
            let a = random_nonzero_poly(&mut rng, 8, 25, 35);
            let b = random_nonzero_poly(&mut rng, 8, 25, 35);
            let prod = &a * &b;

            assert_eq!(prod.div_exact(&a), Some(b.clone()));
            assert_eq!(prod.div_exact(&b), Some(a.clone()));

            // Adding a nonzero polynomial of strictly smaller degree than a makes it inexact
            if let Some(da) = a.degree()
                && da >= 1
            {
                let rem = random_nonzero_poly(&mut rng, da - 1, 15, 25);
                let perturbed = &prod + &rem;
                assert_eq!(perturbed.div_exact(&a), None);
            }
        }
    }

    #[test]
    fn pseudo_div_edge_cases() {
        let b = Poly::from_i64s(&[3, -2, 5]);

        // Zero dividend
        assert_eq!(
            Poly::zero().pseudo_div_rem(&b),
            (Poly::zero(), Poly::zero())
        );
        assert_eq!(Poly::zero().pseudo_rem(&b), Poly::zero());

        // deg(a) < deg(b)
        let small = Poly::from_i64s(&[7, -4]);
        assert_eq!(small.pseudo_div_rem(&b), (Poly::zero(), small.clone()));
        assert_eq!(small.pseudo_rem(&b), small);

        // Constant dividend and constant divisor (positive and negative)
        for (ac, bc) in [(5, 3), (-5, 3), (5, -3), (-5, -3), (6, 2)] {
            let a = Poly::constant(ac);
            let c = Poly::constant(bc);
            let (q, r) = a.pseudo_div_rem(&c);
            assert_eq!(r, Poly::zero());
            assert_eq!(r, a.pseudo_rem(&c));
            assert_eq!(q, Poly::constant(ac));
            assert_eq!(a.scalar_mul(&Int::from(bc)), &q * &c);
        }

        // Equal degree with cancellation dropping remainder by multiple degrees
        let eq_a = Poly::from_i64s(&[1, 2, 6, 4]); // 4x^3 + 6x^2 + 2x + 1
        let eq_b = Poly::from_i64s(&[5, 3, 9, 6]); // 6x^3 + 9x^2 + 3x + 5
        // 6*eq_a - 4*eq_b = (12-12)x + (6-20) = -14 (drops from deg 3 straight to deg 0!)
        let (q, r) = eq_a.pseudo_div_rem(&eq_b);
        assert_eq!(q, Poly::constant(4));
        assert_eq!(r, Poly::constant(-14));
        assert_eq!(r, eq_a.pseudo_rem(&eq_b));
        assert_eq!(eq_a.scalar_mul(&Int::from(6)), &(&q * &eq_b) + &r);

        // Exact multiple: a = u * b => r == 0 and q == lc(b)^(deg(u)+1) * u
        let u = Poly::from_i64s(&[2, 0, -3, 1]);
        let prod = &u * &b;
        let (q, r) = prod.pseudo_div_rem(&b);
        assert!(r.is_zero());
        assert!(prod.pseudo_rem(&b).is_zero());
        let scale = int::power(b.leading_coeff().unwrap(), u.degree().unwrap() as u32 + 1);
        assert_eq!(q, u.scalar_mul(&scale));

        // Multiple vanishing intermediate steps with negative leading coefficient
        let sparse_a = Poly::from_i64s(&[1, 0, 0, 0, 0, 0, 1]); // x^6 + 1
        let sparse_b = Poly::from_i64s(&[-3, 0, -3]); // -3x^2 - 3
        let (q, r) = sparse_a.pseudo_div_rem(&sparse_b);
        assert_eq!(r, sparse_a.pseudo_rem(&sparse_b));
        let scale = int::power(&Int::from(-3), 5);
        assert_eq!(sparse_a.scalar_mul(&scale), &(&q * &sparse_b) + &r);
        assert!(r.is_zero() || r.degree().unwrap() < sparse_b.degree().unwrap());

        // Large arbitrary-precision coefficients (> 128 bits)
        let big = (Int::from(1) << 130u32) + Int::from(99);
        let big_a = Poly::from_coeffs([Int::from(1), big.clone(), Int::from(-5), big.clone()]);
        let big_b = Poly::from_coeffs([Int::from(-2), Int::from(3), -big.clone()]);
        let (q, r) = big_a.pseudo_div_rem(&big_b);
        assert_eq!(r, big_a.pseudo_rem(&big_b));
        let scale = int::power(big_b.leading_coeff().unwrap(), 2);
        assert_eq!(big_a.scalar_mul(&scale), &(&q * &big_b) + &r);
        assert!(r.is_zero() || r.degree().unwrap() < big_b.degree().unwrap());
    }

    #[test]
    #[should_panic(expected = "pseudo division by zero")]
    fn pseudo_div_rem_by_zero_panics() {
        let _ = Poly::from_i64s(&[1, 2, 3]).pseudo_div_rem(&Poly::zero());
    }

    #[test]
    #[should_panic(expected = "pseudo division by zero")]
    fn pseudo_rem_by_zero_panics() {
        let _ = Poly::from_i64s(&[1, 2, 3]).pseudo_rem(&Poly::zero());
    }

    #[test]
    fn pseudo_div_randomized_properties() {
        let mut rng = StdRng::seed_from_u64(0xD17_0003);
        for _ in 0..250 {
            let a = random_poly(&mut rng, 9, 20, 35);
            let b = random_nonzero_poly(&mut rng, 6, 20, 35);

            let (q, r) = a.pseudo_div_rem(&b);
            assert_eq!(r, a.pseudo_rem(&b));

            // Trailing zeros must be trimmed in both q and r
            assert!(q.coeffs().last().is_none_or(|c| !c.is_zero()));
            assert!(r.coeffs().last().is_none_or(|c| !c.is_zero()));

            match (a.degree(), b.degree()) {
                (Some(m), Some(n)) if m >= n => {
                    let delta = (m - n) as u32;
                    let scale = int::power(b.leading_coeff().unwrap(), delta + 1);
                    let lhs = a.scalar_mul(&scale);
                    assert_eq!(lhs, &(&q * &b) + &r);
                    if !r.is_zero() {
                        assert!(r.degree().unwrap() < n);
                    } else {
                        assert_eq!(lhs.div_exact(&b), Some(q));
                    }
                }
                _ => {
                    assert!(q.is_zero());
                    assert_eq!(r, a);
                }
            }
        }
    }
}
