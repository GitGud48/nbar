use crate::int::{self, Int};

use super::Poly;

impl Poly {
    pub fn content(&self) -> Int {
        let mut g = int::zero();
        for c in &self.coeffs {
            if c.is_zero() {
                continue;
            }
            g = int::gcd(&g,c);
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
        let q_len = da-db+1;
        let mut q = vec![int::zero(); q_len];

        for i in (0..q_len).rev() {
            let lead = std::mem::take(&mut rem[i+db]);
            if (lead.is_zero()) {
                continue;
            }
            let qi = int::div_exact(&lead,lcb)?;
            for j in 0..db {
                if !other.coeffs[j].is_zero() {
                    rem[i+j] -= &qi * &other.coeffs[j];
                }
            }
            q[i] = qi;
        }

        if rem[..db].iter().any(|c| !c.is_zero()) {
            return None;
        }
        Some(Self {coeffs: q})
    }

    pub fn pseudo_div_rem(&self, other: &Self) -> (Self, Self) {
        self.pseudo_div_internal::<true>(other)
    }

    pub fn pseudo_rem(&self, other: &Self) -> Self {
        self.pseudo_div_internal::<false>(other).1
    }

    fn pseudo_div_internal<const COMPUTE_Q: bool>(&self, other: &Self) -> (Self, Self) {
        assert!(!other.is_zero(), "pseudo division by zero");
        let (Some(m),Some(n)) = (self.degree(),other.degree()) else {
            return (Self::zero(), self.clone());
        };
        if m < n {
            return (Self::zero(), self.clone());
        }
        let l = other.leading_coeff().unwrap();
        let mut r = self.clone();
        let d = m-n;
        let mut q: Vec<int::Int>;
        if COMPUTE_Q {
            q = vec![int::zero(); d+1];
        } else {
            q = vec![int::zero(); 1];
        }
        for k in (0..=d).rev() {
            if COMPUTE_Q {
                q[k] = r.coeffs.pop().unwrap();
            } else {
                q[0] = r.coeffs.pop().unwrap();
            }
            for j in 0..n+k {
                r.coeffs[j] *= l;
            }
            for j in 0..n {
                if COMPUTE_Q {
                    r.coeffs[j+k] -= &q[k]*&other.coeffs[j];
                } else {
                    r.coeffs[j+k] -= &q[0]*&other.coeffs[j];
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
        (Self {coeffs: q},r)
    }

}
