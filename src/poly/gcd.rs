use crate::int;

use super::Poly;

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
        let a = f.primitive_part();
        let b = g.primitive_part();
        if a.degree().unwrap() < b.degree().unwrap() {
            Self::gcd_primitive_backend(b, a)
        } else {
            Self::gcd_primitive_backend(a, b)
        }
    }

    pub(crate) fn gcd_primitive_backend(mut a: Self, mut b: Self) -> Self {
        loop {
            if b.degree().unwrap() == 0 {
                return Self::one();
            }
            let r = a.pseudo_rem(&b);
            if r.is_zero() {
                return b;
            }
            if r.degree().unwrap() == 0 {
                return Self::one();
            }
            a = b;
            b = r.primitive_part();
        }
    }
}
