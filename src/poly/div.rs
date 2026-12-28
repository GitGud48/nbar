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

    pub fn primitive_part(&self) -> Self {
        if self.is_zero() {
            return Self::zero();
        }
        let g = self.content() * self.leading_sign();
        let mut coeffs = Vec::with_capacity(self.coeffs.len());
        for c in &self.coeffs {
            coeffs.push(int::div_exact_unchecked(c, &g));
        }
        Self { coeffs }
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
        assert_eq!(p.primitive_part(), Poly::from_i64s(&[-2, 3, 1]));
        assert_eq!(Poly::zero().content(), 0);
        assert!(Poly::zero().primitive_part().is_zero());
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
}
