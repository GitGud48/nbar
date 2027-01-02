use rug::{Assign, Complete};

use crate::int::{self, Int};

use super::Poly;

/// First 32 primes strictly below `2^60` (all `> 2^59`), covering ~1920 bits of CRT modulus
/// without any runtime primality testing.
const PRIMES_60: [u64; 32] = [
    1152921504606846883,
    1152921504606846869,
    1152921504606846803,
    1152921504606846797,
    1152921504606846719,
    1152921504606846697,
    1152921504606846607,
    1152921504606846581,
    1152921504606846577,
    1152921504606846523,
    1152921504606846419,
    1152921504606846397,
    1152921504606846347,
    1152921504606846307,
    1152921504606846281,
    1152921504606846269,
    1152921504606846259,
    1152921504606846251,
    1152921504606846223,
    1152921504606846199,
    1152921504606846179,
    1152921504606846097,
    1152921504606846043,
    1152921504606845993,
    1152921504606845977,
    1152921504606845849,
    1152921504606845839,
    1152921504606845789,
    1152921504606845777,
    1152921504606845683,
    1152921504606845657,
    1152921504606845647,
];

pub(crate) struct PrimeGen {
    idx: usize,
    next_cand: u64,
}

impl PrimeGen {
    pub(crate) fn new() -> Self {
        Self {
            idx: 0,
            next_cand: PRIMES_60[PRIMES_60.len() - 1] - 2,
        }
    }

    pub(crate) fn next(&mut self) -> u64 {
        if self.idx < PRIMES_60.len() {
            let p = PRIMES_60[self.idx];
            self.idx += 1;
            return p;
        }
        while self.next_cand > (1u64 << 59) {
            let c = self.next_cand;
            self.next_cand -= 2;
            if is_prime_u64(c) {
                return c;
            }
        }
        panic!("exhausted 60-bit primes");
    }
}

#[inline]
pub(crate) fn mul_mod(a: u64, b: u64, p: u64) -> u64 {
    ((u128::from(a) * u128::from(b)) % u128::from(p)) as u64
}

fn pow_mod(mut base: u64, mut exp: u64, p: u64) -> u64 {
    let mut acc = 1u64;
    base %= p;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = mul_mod(acc, base, p);
        }
        base = mul_mod(base, base, p);
        exp >>= 1;
    }
    acc
}

pub(crate) fn mod_inv(a: u64, p: u64) -> u64 {
    debug_assert!(a != 0 && a < p);
    let (mut t, mut new_t) = (0i128, 1i128);
    let (mut r, mut new_r) = (i128::from(p), i128::from(a));
    while new_r != 0 {
        let q = r / new_r;
        (t, new_t) = (new_t, t - q * new_t);
        (r, new_r) = (new_r, r - q * new_r);
    }
    debug_assert_eq!(r, 1);
    if t < 0 {
        t += i128::from(p);
    }
    t as u64
}

/// Deterministic Miller-Rabin primality test for all `u64` (Sinclair 2011 7-base set).
fn is_prime_u64(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    const SMALL: [u64; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    for p in SMALL {
        if n == p {
            return true;
        }
        if n.is_multiple_of(p) {
            return false;
        }
    }
    let d = (n - 1) >> (n - 1).trailing_zeros();
    let s = (n - 1).trailing_zeros();
    const BASES: [u64; 7] = [2, 325, 9375, 28178, 450775, 9780504, 1795265022];
    'outer: for a in BASES {
        let a = a % n;
        if a == 0 {
            continue;
        }
        let mut x = pow_mod(a, d, n);
        if x == 1 || x == n - 1 {
            continue;
        }
        for _ in 1..s {
            x = mul_mod(x, x, n);
            if x == n - 1 {
                continue 'outer;
            }
        }
        return false;
    }
    true
}

#[inline]
pub(crate) fn int_mod_u64(x: &Int, p: u64, tmp: &mut Int) -> u64 {
    tmp.assign(x % p);
    let r = tmp.to_i64().unwrap();
    if r < 0 { (r + p as i64) as u64 } else { r as u64 }
}

pub(crate) fn reduce_poly_mod(poly: &Poly, p: u64, tmp: &mut Int) -> Vec<u64> {
    poly.coeffs
        .iter()
        .map(|c| int_mod_u64(c, p, tmp))
        .collect()
}

/// Computes modular inverses `inv[k] = k^(-1) mod p` for `1 <= k <= n` in `O(n)`.
fn linear_inverses_mod(n: usize, p: u64) -> Vec<u64> {
    let mut inv = vec![0u64; n + 1];
    if n >= 1 {
        inv[1] = 1;
    }
    for i in 2..=n {
        let iu = i as u64;
        inv[i] = p - mul_mod(p / iu, inv[(p % iu) as usize], p);
    }
    inv
}

/// Computes Newton power sums `S_k = sum_i alpha_i^k mod p` for `0 <= k <= n`
/// from a monic polynomial `monic` (`monic[d] == 1`) in `O(d * n)` using `u128` accumulation.
fn power_sums_mod(monic: &[u64], n: usize, p: u64) -> Vec<u64> {
    let d = monic.len() - 1;
    let p128 = u128::from(p);
    let mut s = vec![0u64; n + 1];
    s[0] = (d as u64) % p;
    for k in 1..=n {
        let mut acc: u128 = if k <= d {
            u128::from(k as u64) * u128::from(monic[d - k])
        } else {
            0
        };
        let limit = d.min(k - 1);
        let mut count = 1usize;
        for j in 1..=limit {
            acc += u128::from(monic[d - j]) * u128::from(s[k - j]);
            count += 1;
            if count == 128 {
                acc %= p128;
                count = 0;
            }
        }
        let rem = (acc % p128) as u64;
        s[k] = if rem == 0 { 0 } else { p - rem };
    }
    s
}

/// Recovers `lead * prod_i (x - gamma_i)` in ascending-degree order from its Newton power sums
/// `s[0..=n]` using `u128` accumulation.
fn poly_from_power_sums_mod(s: &[u64], inv: &[u64], lead: u64, p: u64) -> Vec<u64> {
    let n = s.len() - 1;
    let p128 = u128::from(p);
    let mut c = vec![0u64; n + 1];
    c[0] = 1;
    for k in 1..=n {
        let mut acc: u128 = 0;
        let mut count = 0usize;
        for j in 0..k {
            acc += u128::from(c[j]) * u128::from(s[k - j]);
            count += 1;
            if count == 128 {
                acc %= p128;
                count = 0;
            }
        }
        let rem = (acc % p128) as u64;
        let neg = if rem == 0 { 0 } else { p - rem };
        c[k] = mul_mod(neg, inv[k], p);
    }
    c.reverse();
    for coeff in &mut c {
        *coeff = mul_mod(*coeff, lead, p);
    }
    c
}

/// Bostan-Flajolet-Salvy-Schost (BFSS) composed sum over `F_p`.
fn composed_sum_mod(f: &[u64], g: &[u64], p: u64) -> Vec<u64> {
    let m = f.len() - 1;
    let n = g.len() - 1;
    let deg = m * n;
    let am = f[m];
    let bn = g[n];
    debug_assert!(am != 0 && bn != 0);

    let inv_am = mod_inv(am, p);
    let inv_bn = mod_inv(bn, p);
    let monic_f: Vec<u64> = f.iter().map(|&c| mul_mod(c, inv_am, p)).collect();
    let monic_g: Vec<u64> = g.iter().map(|&c| mul_mod(c, inv_bn, p)).collect();

    let mut sf = power_sums_mod(&monic_f, deg, p);
    let mut sg = power_sums_mod(&monic_g, deg, p);

    let inv = linear_inverses_mod(deg, p);
    let mut fact = vec![1u64; deg + 1];
    let mut inv_fact = vec![1u64; deg + 1];
    for k in 1..=deg {
        fact[k] = mul_mod(fact[k - 1], k as u64, p);
        inv_fact[k] = mul_mod(inv_fact[k - 1], inv[k], p);
    }

    for k in 0..=deg {
        sf[k] = mul_mod(sf[k], inv_fact[k], p);
        sg[k] = mul_mod(sg[k], inv_fact[k], p);
    }

    let p128 = u128::from(p);
    let mut sr = vec![0u64; deg + 1];
    for k in 0..=deg {
        let mut acc: u128 = 0;
        let mut count = 0usize;
        for r in 0..=k {
            acc += u128::from(sf[r]) * u128::from(sg[k - r]);
            count += 1;
            if count == 128 {
                acc %= p128;
                count = 0;
            }
        }
        sr[k] = mul_mod((acc % p128) as u64, fact[k], p);
    }

    let lead = mul_mod(pow_mod(am, n as u64, p), pow_mod(bn, m as u64, p), p);
    poly_from_power_sums_mod(&sr, &inv, lead, p)
}

/// Bostan-Flajolet-Salvy-Schost (BFSS) composed product over `F_p`.
fn composed_product_mod(f: &[u64], g: &[u64], p: u64) -> Vec<u64> {
    let m = f.len() - 1;
    let n = g.len() - 1;
    let deg = m * n;
    let am = f[m];
    let bn = g[n];
    debug_assert!(am != 0 && bn != 0);

    let inv_am = mod_inv(am, p);
    let inv_bn = mod_inv(bn, p);
    let monic_f: Vec<u64> = f.iter().map(|&c| mul_mod(c, inv_am, p)).collect();
    let monic_g: Vec<u64> = g.iter().map(|&c| mul_mod(c, inv_bn, p)).collect();

    let sf = power_sums_mod(&monic_f, deg, p);
    let sg = power_sums_mod(&monic_g, deg, p);
    let sr: Vec<u64> = sf
        .iter()
        .zip(&sg)
        .map(|(&a, &b)| mul_mod(a, b, p))
        .collect();

    let inv = linear_inverses_mod(deg, p);
    let lead = mul_mod(pow_mod(am, n as u64, p), pow_mod(bn, m as u64, p), p);
    poly_from_power_sums_mod(&sr, &inv, lead, p)
}

fn norm2_sq_bits(poly: &Poly) -> u64 {
    let mut sum = int::zero();
    for c in &poly.coeffs {
        sum += c * c;
    }
    u64::from(sum.significant_bits())
}

/// Modular CRT driver for composed sum / composed product over `Z[x]`.
///
/// Guarantees exact reconstruction using the provable Mahler/Landau bound:
/// `max_k |[x^k] R(x)| < 2^bound_bits`, requiring `M = prod p_i >= 2^(bound_bits + 1) > 2B`.
fn composed_crt(
    f: &Poly,
    g: &Poly,
    bound_bits: u64,
    mod_fn: impl Fn(&[u64], &[u64], u64) -> Vec<u64>,
) -> Poly {
    let deg = f.degree().unwrap() * g.degree().unwrap();
    let am = f.leading_coeff().unwrap();
    let bn = g.leading_coeff().unwrap();
    let mut primes = PrimeGen::new();
    let mut tmp = int::zero();

    let next_good_prime = |primes: &mut PrimeGen, tmp: &mut Int| -> u64 {
        loop {
            let p = primes.next();
            debug_assert!(u128::from(p) > deg as u128);
            if int_mod_u64(am, p, tmp) != 0 && int_mod_u64(bn, p, tmp) != 0 {
                return p;
            }
        }
    };

    let p0 = next_good_prime(&mut primes, &mut tmp);
    let f0 = reduce_poly_mod(f, p0, &mut tmp);
    let g0 = reduce_poly_mod(g, p0, &mut tmp);
    let r0 = mod_fn(&f0, &g0, p0);

    // Single-prime fast path: every 60-bit prime satisfies p > 2^59, so if 2B < 2^59 we are done.
    if bound_bits < 59 {
        let half = p0 / 2;
        let coeffs: Vec<Int> = r0
            .into_iter()
            .map(|r| {
                if r > half {
                    Int::from(r as i64 - p0 as i64)
                } else {
                    Int::from(r)
                }
            })
            .collect();
        return Poly::from_coeffs(coeffs);
    }

    let mut modulus = Int::from(p0);
    let mut coeffs: Vec<Int> = r0.into_iter().map(Int::from).collect();
    let target_bits = bound_bits + 2;

    while u64::from(modulus.significant_bits()) < target_bits {
        let p = next_good_prime(&mut primes, &mut tmp);
        let fp = reduce_poly_mod(f, p, &mut tmp);
        let gp = reduce_poly_mod(g, p, &mut tmp);
        let rp = mod_fn(&fp, &gp, p);

        let m_mod_p = int_mod_u64(&modulus, p, &mut tmp);
        let inv_m = mod_inv(m_mod_p, p);

        for (c, r) in coeffs.iter_mut().zip(rp) {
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
    }

    let half_mod = (&modulus >> 1u32).complete();
    for c in &mut coeffs {
        if *c > half_mod {
            *c -= &modulus;
        }
    }
    Poly::from_coeffs(coeffs)
}

impl Poly {
    /// Returns `den^d * self(x - num / den)` where `d = deg(self)` and `den > 0`.
    ///
    /// If `alpha` is a root of `self`, then `alpha + num / den` is a root of the returned polynomial.
    pub fn shift_rational(&self, num: &Int, den: &Int) -> Self {
        assert!(*den > 0, "denominator must be positive");
        let Some(d) = self.degree() else {
            return Self::zero();
        };
        if d == 0 || num.is_zero() {
            if *den == 1 || d == 0 {
                return self.clone();
            }
            let scale = int::power(den, d as u32);
            return self.scalar_mul(&scale);
        }

        let mut coeffs = self.coeffs.clone();
        let den_is_one = int::is_one(den);

        if !den_is_one {
            let mut den_pow = int::one();
            for i in (0..d).rev() {
                den_pow *= den;
                coeffs[i] *= &den_pow;
            }
        }

        // In-place Ruffini-Horner Taylor shift by t = -num:
        // transforms sum c_i y^i into sum c_i (y + t)^i.
        let t = (-num).complete();
        let mut prod = int::zero();
        for i in 0..d {
            for j in (i..d).rev() {
                prod.assign(&coeffs[j + 1] * &t);
                coeffs[j] += &prod;
            }
        }

        if !den_is_one {
            let mut den_pow = int::one();
            for coeff in &mut coeffs[1..] {
                den_pow *= den;
                *coeff *= &den_pow;
            }
        }

        Self::from_coeffs(coeffs)
    }

    /// Returns `num^d * self((den / num) * x) = sum_{i=0}^d a_i * num^(d-i) * den^i * x^i`
    /// where `d = deg(self)`, `num != 0`, and `den > 0`.
    ///
    /// If `alpha` is a root of `self`, then `alpha * (num / den)` is a root of the returned polynomial.
    pub fn scale_rational(&self, num: &Int, den: &Int) -> Self {
        assert!(!num.is_zero(), "scale numerator must be nonzero");
        assert!(*den > 0, "scale denominator must be positive");
        let Some(d) = self.degree() else {
            return Self::zero();
        };
        if d == 0 {
            return self.clone();
        }

        let mut coeffs = self.coeffs.clone();
        if !int::is_one(num) {
            let mut num_pow = int::one();
            for i in (0..d).rev() {
                num_pow *= num;
                coeffs[i] *= &num_pow;
            }
        }
        if !int::is_one(den) {
            let mut den_pow = int::one();
            for coeff in &mut coeffs[1..] {
                den_pow *= den;
                *coeff *= &den_pow;
            }
        }
        Self::from_coeffs(coeffs)
    }

    /// Returns a polynomial `Q(y)` of degree `deg(self)` whose roots are the squares `alpha_i^2`
    /// of the roots of `self`: `Q(y) = (-1)^d * (E(y)^2 - y * O(y)^2)` where `self(x) = E(x^2) + x O(x^2)`.
    pub fn square_roots_poly(&self) -> Self {
        let Some(d) = self.degree() else {
            return Self::zero();
        };
        if d == 0 {
            return Self::constant((&self.coeffs[0] * &self.coeffs[0]).complete());
        }
        let mut even = Vec::with_capacity(d / 2 + 1);
        let mut odd = Vec::with_capacity(d.div_ceil(2));
        for (i, c) in self.coeffs.iter().enumerate() {
            if i % 2 == 0 {
                even.push(c.clone());
            } else {
                odd.push(c.clone());
            }
        }
        let e = Self::from_coeffs(even);
        let o = Self::from_coeffs(odd);
        let e2 = &e * &e;
        let yo2 = (&o * &o).shift_left(1);
        if d % 2 == 0 { &e2 - &yo2 } else { &yo2 - &e2 }
    }

    /// Computes the composed sum polynomial:
    ///
    /// `R(x) = lc(f)^deg(g) * lc(g)^deg(f) * prod_{i,j} (x - (alpha_i + beta_j))`
    ///
    /// which equals `(-1)^(deg(f) * deg(g)) * Res_y(f(x - y), g(y))` in `Z[x]`.
    pub fn composed_sum(f: &Self, g: &Self) -> Self {
        let (Some(m), Some(n)) = (f.degree(), g.degree()) else {
            return Self::zero();
        };
        if m == 0 {
            return Self::constant(int::power(f.leading_coeff().unwrap(), n as u32));
        }
        if n == 0 {
            return Self::constant(int::power(g.leading_coeff().unwrap(), m as u32));
        }

        if n == 1 {
            let b0 = &g.coeffs[0];
            let b1 = &g.coeffs[1];
            return if *b1 > 0 {
                f.shift_rational(&(-b0).complete(), b1)
            } else {
                let mut res = f.shift_rational(b0, &(-b1).complete());
                if m % 2 == 1 {
                    res.neg_in_place();
                }
                res
            };
        }
        if m == 1 {
            return Self::composed_sum(g, f);
        }

        let bp = norm2_sq_bits(f);
        let bq = norm2_sq_bits(g);
        let norm_bits = ((n as u64) * bp + (m as u64) * bq).div_ceil(2);
        let bound_bits = 2 * ((m * n) as u64) + norm_bits;
        composed_crt(f, g, bound_bits, composed_sum_mod)
    }

    /// Computes the composed product polynomial:
    ///
    /// `R(x) = lc(f)^deg(g) * lc(g)^deg(f) * prod_{i,j} (x - alpha_i * beta_j)`
    ///
    /// which equals `(-1)^(deg(f) * deg(g)) * Res_y(y^deg(f) * f(x / y), g(y))` in `Z[x]`.
    pub fn composed_product(f: &Self, g: &Self) -> Self {
        let (Some(m), Some(n)) = (f.degree(), g.degree()) else {
            return Self::zero();
        };
        if m == 0 {
            return Self::constant(int::power(f.leading_coeff().unwrap(), n as u32));
        }
        if n == 0 {
            return Self::constant(int::power(g.leading_coeff().unwrap(), m as u32));
        }

        // Factor out powers of x from f and g to reduce degree and handle zero roots directly.
        let rf = f.coeffs.iter().take_while(|c| c.is_zero()).count();
        let rg = g.coeffs.iter().take_while(|c| c.is_zero()).count();
        let f_trim = if rf > 0 {
            Self {
                coeffs: f.coeffs[rf..].to_vec(),
            }
        } else {
            f.clone()
        };
        let g_trim = if rg > 0 {
            Self {
                coeffs: g.coeffs[rg..].to_vec(),
            }
        } else {
            g.clone()
        };
        let m_trim = m - rf;
        let n_trim = n - rg;
        let zero_mult = m * n - m_trim * n_trim;

        let core = if m_trim == 0 || n_trim == 0 {
            let lead = int::power(f.leading_coeff().unwrap(), n as u32)
                * int::power(g.leading_coeff().unwrap(), m as u32);
            Self::constant(lead)
        } else if m_trim == 1 || n_trim == 1 {
            let (base, lin, base_deg) = if n_trim == 1 {
                (&f_trim, &g_trim, m_trim)
            } else {
                (&g_trim, &f_trim, n_trim)
            };
            let b0 = &lin.coeffs[0];
            let b1 = &lin.coeffs[1];
            let mut prod = if *b1 > 0 {
                base.scale_rational(&(-b0).complete(), b1)
            } else {
                let mut res = base.scale_rational(b0, &(-b1).complete());
                if base_deg % 2 == 1 {
                    res.neg_in_place();
                }
                res
            };
            if rf > 0 || rg > 0 {
                let extra = int::power(f.leading_coeff().unwrap(), rg as u32)
                    * int::power(g.leading_coeff().unwrap(), rf as u32);
                prod = prod.scalar_mul(&extra);
            }
            prod
        } else {
            let bp = norm2_sq_bits(&f_trim);
            let bq = norm2_sq_bits(&g_trim);
            let norm_bits = ((n_trim as u64) * bp + (m_trim as u64) * bq).div_ceil(2);
            let bound_bits = ((m_trim * n_trim) as u64) + norm_bits;
            let mut prod = composed_crt(&f_trim, &g_trim, bound_bits, composed_product_mod);
            if rf > 0 || rg > 0 {
                let extra = int::power(f.leading_coeff().unwrap(), rg as u32)
                    * int::power(g.leading_coeff().unwrap(), rf as u32);
                prod = prod.scalar_mul(&extra);
            }
            prod
        };

        core.shift_left(zero_mult)
    }

    /// Computes the exact univariate resultant `Res(f, g) ∈ Z` using the subresultant PRS
    /// (Cohen Algorithm 3.3.7).
    pub fn resultant(f: &Self, g: &Self) -> Int {
        let (Some(mut da), Some(mut db)) = (f.degree(), g.degree()) else {
            return int::zero();
        };
        if da == 0 && db == 0 {
            return int::one();
        }
        if da == 0 {
            return int::power(f.leading_coeff().unwrap(), db as u32);
        }
        if db == 0 {
            return int::power(g.leading_coeff().unwrap(), da as u32);
        }

        let ca = f.content();
        let cb = g.content();
        let mut a = f.div_content();
        let mut b = g.div_content();
        let content_factor = int::power(&ca, db as u32) * int::power(&cb, da as u32);

        let mut sign: i8 = 1;
        if da < db {
            std::mem::swap(&mut a, &mut b);
            std::mem::swap(&mut da, &mut db);
            if (da & 1) == 1 && (db & 1) == 1 {
                sign = -sign;
            }
        }

        let mut g_coeff = int::one();
        let mut h = int::one();

        loop {
            let delta = (da - db) as u32;
            if (da & 1) == 1 && (db & 1) == 1 {
                sign = -sign;
            }
            let r = a.pseudo_rem(&b);
            if r.is_zero() {
                return int::zero();
            }

            let denom = int::power(&h, delta) * &g_coeff;
            a = b;
            da = db;
            b = r.scalar_div_exact_unchecked(&denom);
            db = b.degree().unwrap();

            g_coeff = a.leading_coeff().unwrap().clone();
            match delta {
                0 => {}
                1 => h = g_coeff.clone(),
                _ => {
                    h = int::div_exact_unchecked(
                        &int::power(&g_coeff, delta),
                        &int::power(&h, delta - 1),
                    );
                }
            }

            if db == 0 {
                let lc_b = b.leading_coeff().unwrap();
                let res_h = if da == 1 {
                    lc_b.clone()
                } else {
                    int::div_exact_unchecked(
                        &int::power(lc_b, da as u32),
                        &int::power(&h, (da - 1) as u32),
                    )
                };
                let mut out = res_h * content_factor;
                if sign < 0 {
                    int::neg(&mut out);
                }
                return out;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::rngs::StdRng;
    use rand::{RngExt, SeedableRng};

    fn random_nonzero_poly(rng: &mut StdRng, max_deg: usize, bound: i64) -> Poly {
        let deg = rng.random_range(1..=max_deg);
        let mut coeffs = Vec::with_capacity(deg + 1);
        for _ in 0..deg {
            coeffs.push(rng.random_range(-bound..=bound));
        }
        let mut lc = 0;
        while lc == 0 {
            lc = rng.random_range(-bound..=bound);
        }
        coeffs.push(lc);
        Poly::from_i64s(&coeffs)
    }

    #[test]
    fn prime_table_is_all_prime_and_in_range() {
        for &p in &PRIMES_60 {
            assert!(p > (1u64 << 59) && p < (1u64 << 60));
            assert!(is_prime_u64(p), "{p} must be prime");
        }
        // Exercise fallback beyond the static table
        let mut pg = PrimeGen::new();
        let mut prev = u64::MAX;
        for _ in 0..40 {
            let p = pg.next();
            assert!(p < prev);
            assert!(is_prime_u64(p));
            prev = p;
        }
    }

    #[test]
    fn shift_and_scale_rational_identities() {
        // P(x) = 3x^2 - 2x + 1, shifted by +1/2 -> 2^2 P(x - 1/2) = 12x^2 - 20x + 11
        let p = Poly::from_i64s(&[1, -2, 3]);
        assert_eq!(
            p.shift_rational(&Int::from(1), &Int::from(2)),
            Poly::from_i64s(&[11, -20, 12])
        );
        // Shifted by +1 -> (x-1)^2 - 2 = x^2 - 2x - 1
        assert_eq!(
            Poly::from_i64s(&[-2, 0, 1]).shift_rational(&Int::from(1), &Int::from(1)),
            Poly::from_i64s(&[-1, -2, 1])
        );
        // Scale 2x - 3 (root 3/2) by -2/5 -> root -3/5: (-3)(-2) + 2(5)x = 10x + 6
        assert_eq!(
            Poly::from_i64s(&[-3, 2]).scale_rational(&Int::from(-2), &Int::from(5)),
            Poly::from_i64s(&[6, 10])
        );

        // Consistency with composed_sum / composed_product against linear polynomial q*x - p
        let mut rng = StdRng::seed_from_u64(0x541F_7001);
        for _ in 0..40 {
            let f = random_nonzero_poly(&mut rng, 5, 10);
            let num = Int::from(rng.random_range(-9..=9));
            let den = Int::from(rng.random_range(1..=9));
            let lin = Poly::from_coeffs([(-&num).complete(), den.clone()]);

            assert_eq!(f.shift_rational(&num, &den), Poly::composed_sum(&f, &lin));
            if !num.is_zero() {
                assert_eq!(
                    f.scale_rational(&num, &den),
                    Poly::composed_product(&f, &lin)
                );
            }
        }
    }

    #[test]
    fn resultant_exact_cases() {
        // (-2x + 3, -3x + 5) -> det = -1
        assert_eq!(
            Poly::resultant(&Poly::from_i64s(&[3, -2]), &Poly::from_i64s(&[5, -3])),
            -1
        );
        // (-2x^2 + 3x - 1, -3x + 2) -> +1
        assert_eq!(
            Poly::resultant(&Poly::from_i64s(&[-1, 3, -2]), &Poly::from_i64s(&[2, -3])),
            1
        );
        // (x^3 + 2, -3x^2) -> -108
        assert_eq!(
            Poly::resultant(&Poly::from_i64s(&[2, 0, 0, 1]), &Poly::from_i64s(&[0, 0, -3])),
            -108
        );
        // Common root => resultant 0
        let common = Poly::from_i64s(&[-1, 2]);
        let f = &common * &Poly::from_i64s(&[3, -1, 2]);
        let g = &common * &Poly::from_i64s(&[-5, 4, 1]);
        assert_eq!(Poly::resultant(&f, &g), 0);

        // Discriminant check: Res(f, f') = (-1)^(d(d-1)/2) * a_d * disc(f)
        // For ax^2 + bx + c: Res = -a * (b^2 - 4ac)
        let quad = Poly::from_i64s(&[7, -5, 3]); // 3x^2 - 5x + 7, disc = 25 - 84 = -59
        assert_eq!(Poly::resultant(&quad, &quad.derivative()), -3 * (-59));
    }

    #[test]
    fn composed_sum_and_product_exact_cases() {
        // sqrt(2) + sqrt(3): x^4 - 10x^2 + 1
        let f = Poly::from_i64s(&[-2, 0, 1]);
        let g = Poly::from_i64s(&[-3, 0, 1]);
        assert_eq!(Poly::composed_sum(&f, &g), Poly::from_i64s(&[1, 0, -10, 0, 1]));
        // sqrt(2) * sqrt(3): (x^2 - 6)^2 = x^4 - 12x^2 + 36
        assert_eq!(
            Poly::composed_product(&f, &g),
            Poly::from_i64s(&[36, 0, -12, 0, 1])
        );

        // Non-monic: (2x - 1) and (3x - 1) -> 6x - 5 and 6x - 1
        let half = Poly::from_i64s(&[-1, 2]);
        let third = Poly::from_i64s(&[-1, 3]);
        assert_eq!(Poly::composed_sum(&half, &third), Poly::from_i64s(&[-5, 6]));
        assert_eq!(
            Poly::composed_product(&half, &third),
            Poly::from_i64s(&[-1, 6])
        );

        // Non-monic quadratics: (2x^2 - 3) * (5x^2 - 7) -> (10x^2 - 21)^2 = 100x^4 - 420x^2 + 441
        assert_eq!(
            Poly::composed_product(&Poly::from_i64s(&[-3, 0, 2]), &Poly::from_i64s(&[-7, 0, 5])),
            Poly::from_i64s(&[441, 0, -420, 0, 100])
        );

        // Polynomials with root at 0: (2x^2 - x) and (3x - 1)
        // Roots: {0, 1/2} and {1/3}. Products: {0, 1/6}, lc = 2^1 * 3^2 = 18 => 18x^2 - 3x
        assert_eq!(
            Poly::composed_product(&Poly::from_i64s(&[0, -1, 2]), &Poly::from_i64s(&[-1, 3])),
            Poly::from_i64s(&[0, -3, 18])
        );

        // Zero and constant edge cases
        assert_eq!(Poly::composed_sum(&Poly::zero(), &f), Poly::zero());
        assert_eq!(Poly::composed_product(&f, &Poly::zero()), Poly::zero());
        assert_eq!(Poly::composed_sum(&Poly::constant(-3), &f), Poly::constant(9));
        assert_eq!(
            Poly::composed_product(&Poly::constant(-3), &f),
            Poly::constant(9)
        );
    }

    #[test]
    fn composed_ops_differential_against_univariate_resultant() {
        let mut rng = StdRng::seed_from_u64(0xBF55_0001);
        for _ in 0..50 {
            let f = random_nonzero_poly(&mut rng, 4, 15);
            let g = random_nonzero_poly(&mut rng, 4, 15);
            let m = f.degree().unwrap();
            let n = g.degree().unwrap();
            let sign = if (m * n) % 2 == 1 { -1 } else { 1 };

            let sum = Poly::composed_sum(&f, &g);
            let prod = Poly::composed_product(&f, &g);

            // Commutativity
            assert_eq!(sum, Poly::composed_sum(&g, &f));
            assert_eq!(prod, Poly::composed_product(&g, &f));

            // Pointwise identity against univariate resultant at several x0:
            // composed_sum(f, g)(x0) == (-1)^(mn) * Res_y(f(x0 - y), g(y))
            for x0_i64 in [-3i64, 0, 2, 5] {
                let x0 = Int::from(x0_i64);
                // f(x0 - y): first shift f(t) -> f(t + x0) = shift_rational(-x0, 1), then negate odd terms
                let mut f_sub_y = f.shift_rational(&(-&x0).complete(), &int::one());
                f_sub_y.neg_odd_terms();
                let res_sum = Poly::resultant(&f_sub_y, &g) * sign;
                assert_eq!(sum.eval(&x0), res_sum, "sum eval mismatch for f={f}, g={g}, x0={x0}");

                // For composed_product when f(0) != 0 and x0 != 0:
                // y^m * f(x0 / y) = sum_i f_i * x0^i * y^(m - i)
                if !f.coeffs[0].is_zero() && x0_i64 != 0 {
                    let mut f_div_y_coeffs = vec![int::zero(); m + 1];
                    let mut x0_pow = int::one();
                    for i in 0..=m {
                        f_div_y_coeffs[m - i] = (&f.coeffs[i] * &x0_pow).complete();
                        x0_pow *= &x0;
                    }
                    let f_div_y = Poly::from_coeffs(f_div_y_coeffs);
                    let res_prod = Poly::resultant(&f_div_y, &g) * sign;
                    assert_eq!(
                        prod.eval(&x0),
                        res_prod,
                        "prod eval mismatch for f={f}, g={g}, x0={x0}"
                    );
                }
            }
        }
    }

    #[test]
    fn composed_ops_multi_prime_large_coefficients() {
        // Large coefficients (> 100 bits) and higher degree (deg 5 x deg 5 = deg 25)
        // forcing multi-prime CRT reconstruction well beyond 60 bits.
        let big = (Int::from(1) << 90u32) + Int::from(12345);
        let f = Poly::from_coeffs([
            Int::from(-3),
            big.clone(),
            Int::from(-7),
            Int::from(2),
            Int::from(-1),
            Int::from(3),
        ]);
        let g = Poly::from_coeffs([
            Int::from(5),
            Int::from(-2),
            Int::from(&big * 3),
            Int::from(1),
            Int::from(-4),
            Int::from(2),
        ]);

        let sum = Poly::composed_sum(&f, &g);
        let prod = Poly::composed_product(&f, &g);
        assert_eq!(sum.degree(), Some(25));
        assert_eq!(prod.degree(), Some(25));

        // Verify exact pointwise agreement against Res_y at x0 = 2
        let x0 = Int::from(2);
        let mut f_sub_y = f.shift_rational(&(-&x0).complete(), &int::one());
        f_sub_y.neg_odd_terms();
        assert_eq!(sum.eval(&x0), -Poly::resultant(&f_sub_y, &g));

        let mut f_div_y_coeffs = vec![int::zero(); 6];
        let mut x0_pow = int::one();
        for i in 0..=5 {
            f_div_y_coeffs[5 - i] = (&f.coeffs[i] * &x0_pow).complete();
            x0_pow *= &x0;
        }
        assert_eq!(
            prod.eval(&x0),
            -Poly::resultant(&Poly::from_coeffs(f_div_y_coeffs), &g)
        );
    }
}
