mod div;
mod gcd;
mod resultant;
mod sqfree;
pub(crate) mod sturm;

pub use sturm::SturmSeq;

use std::fmt;

use std::ops::{Add, Mul, Neg, Sub};

use crate::dyadic::Dyadic;
use crate::int::{self, Int};
use rug::{Assign, Complete};

#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
pub struct Poly {
    coeffs: Vec<Int>,
}

impl Poly {
    #[inline]
    pub fn zero() -> Self {
        Self { coeffs: Vec::new() }
    }

    #[inline]
    pub fn one() -> Self {
        Self {
            coeffs: vec![int::one()],
        }
    }

    pub fn constant(c: impl Into<Int>) -> Self {
        let c = c.into();
        if c.is_zero() {
            Self::zero()
        } else {
            Self { coeffs: vec![c] }
        }
    }

    #[inline]
    pub fn x() -> Self {
        Self {
            coeffs: vec![int::zero(), int::one()],
        }
    }

    #[inline]
    pub fn from_i64s(coeffs: &[i64]) -> Self {
        Self::from_coeffs(coeffs.iter().copied())
    }

    fn trim(&mut self) {
        while self.coeffs.last().is_some_and(int::is_zero) {
            self.coeffs.pop();
        }
    }

    pub fn from_coeffs(coeffs: impl IntoIterator<Item = impl Into<Int>>) -> Self {
        let c = coeffs.into_iter().map(|a| a.into()).collect();
        let mut p = Self { coeffs: c };
        p.trim();
        p
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.coeffs.is_empty()
    }

    #[inline]
    pub fn is_one(&self) -> bool {
        self.coeffs.len() == 1 && self.coeffs[0] == 1
    }

    #[inline]
    pub fn coeffs(&self) -> &Vec<Int> {
        &self.coeffs
    }

    #[inline]
    pub fn coeff(&self, i: usize) -> Option<&Int> {
        self.coeffs.get(i)
    }

    #[inline]
    pub fn leading_coeff(&self) -> Option<&Int> {
        self.coeffs.last()
    }

    #[inline]
    pub fn leading_sign(&self) -> i8 {
        self.leading_coeff().map_or(0, int::sign)
    }

    #[inline]
    pub fn degree(&self) -> Option<usize> {
        self.coeffs.len().checked_sub(1)
    }

    pub fn neg_in_place(&mut self) {
        for x in &mut self.coeffs {
            int::neg(x);
        }
    }

    pub fn neg_odd_terms(&mut self) {
        for i in (1..self.coeffs.len()).step_by(2) {
            int::neg(&mut self.coeffs[i]);
        }
    }

    pub fn scalar_mul(&self, c: &Int) -> Self {
        if self.is_zero() || c.is_zero() {
            return Self::zero();
        }
        Self {
            coeffs: self.coeffs.iter().map(|a| (a * c).complete()).collect(),
        }
    }

    pub fn scalar_div_exact(&self, c: &Int) -> Option<Self> {
        if c.is_zero() {
            return None;
        } else if self.is_zero() {
            return Some(Self::zero());
        }
        let mut out = Vec::with_capacity(self.coeffs.len());
        for a in &self.coeffs {
            out.push(int::div_exact(a, c)?);
        }
        Some(Self { coeffs: out })
    }

    pub fn scalar_div_exact_unchecked(&self, c: &Int) -> Self {
        debug_assert!(!c.is_zero(), "division by zero");
        Self {
            coeffs: self
                .coeffs
                .iter()
                .map(|a| int::div_exact_unchecked(a, c))
                .collect(),
        }
    }

    pub fn shift_left(&self, k: usize) -> Self {
        if self.is_zero() || k == 0 {
            return self.clone();
        }
        let mut out = Vec::with_capacity(self.coeffs.len() + k);
        out.resize_with(k, int::zero);
        out.extend(self.coeffs.iter().cloned());
        Self { coeffs: out }
    }

    pub fn derivative(&self) -> Self {
        if self.coeffs.len() <= 1 {
            return Self::zero();
        }
        let mut out = Vec::with_capacity(self.coeffs.len() - 1);
        for i in 1..self.coeffs.len() {
            out.push((&self.coeffs[i] * i).complete());
        }
        Self { coeffs: out }
    }

    pub fn eval(&self, x: &Int) -> Int {
        let mut acc = int::zero();
        for c in self.coeffs.iter().rev() {
            acc *= x;
            acc += c;
        }
        acc
    }

    pub fn pow(&self, k: u32) -> Self {
        match k {
            0 => return Self::one(),
            1 => return self.clone(),
            _ => {}
        }
        if self.is_zero() {
            return Self::zero();
        }
        if self.coeffs.iter().filter(|a| !a.is_zero()).take(2).count() == 1 {
            let d = self.degree().unwrap() * (k as usize);
            let mut out = vec![int::zero(); d + 1];
            out[d] = int::power(&self.coeffs[self.degree().unwrap()], k);
        }
        let mut acc = self.clone();
        for _ in 1..k {
            acc = &acc * self;
        }
        acc
    }

    pub fn sign_at_dyadic(&self, x: &Dyadic) -> i8 {
        let Some(lead) = self.leading_coeff() else {
            return 0;
        };
        if x.is_zero() {
            return int::sign(&self.coeffs[0]);
        }

        if x.exp() >= 0 {
            let x_int = (x.mantissa() << (x.exp() as usize)).complete();
            return int::sign(&self.eval(&x_int));
        }

        let k = (-x.exp()) as usize;
        let mut acc = lead.clone();
        let mut tmp = int::zero();
        let mut shift = 0usize;
        for c in self.coeffs[..self.coeffs.len() - 1].iter().rev() {
            acc *= x.mantissa();
            shift += k;
            if !c.is_zero() {
                tmp.assign(c);
                tmp <<= shift;
                acc += &tmp;
            }
        }
        int::sign(&acc)
    }

    pub fn sign_at_pos_inf(&self) -> i8 {
        if self.is_zero() {
            return 0;
        }
        self.leading_sign()
    }

    pub fn sign_at_neg_inf(&self) -> i8 {
        if self.is_zero() {
            return 0;
        }
        let s = self.leading_sign();
        if self.degree().unwrap() % 2 == 1 {
            -s
        } else {
            s
        }
    }

    pub fn cauchy_root_bound(&self) -> Option<Dyadic> {
        if self.is_zero() {
            return None;
        }
        if self.coeffs.len() == 1 {
            return Some(Dyadic::one());
        }
        let m = self.coeffs[..self.coeffs.len() - 1]
            .iter()
            .max_by(|a, b| a.cmp_abs(b))
            .unwrap();
        if m.is_zero() {
            return Some(Dyadic::one());
        }
        let b_d = self.leading_coeff().unwrap().significant_bits() - 1;
        let num = m.abs_ref().complete() + (int::one() << b_d);
        let man = int::one() << int::ceil_log2(&num);
        Some(Dyadic::new(man, -(b_d as i32)))
    }
}

macro_rules! impl_binop_variants {
    ($trait:ident, $method:ident) => {
        // Poly op Poly
        impl std::ops::$trait<Poly> for Poly {
            type Output = Poly;

            #[inline]
            fn $method(self, rhs: Poly) -> Poly {
                std::ops::$trait::$method(&self, &rhs)
            }
        }

        // Poly op &Poly
        impl std::ops::$trait<&Poly> for Poly {
            type Output = Poly;

            #[inline]
            fn $method(self, rhs: &Poly) -> Poly {
                std::ops::$trait::$method(&self, rhs)
            }
        }

        // &Poly op Poly
        impl std::ops::$trait<Poly> for &Poly {
            type Output = Poly;

            #[inline]
            fn $method(self, rhs: Poly) -> Poly {
                std::ops::$trait::$method(self, &rhs)
            }
        }
    };
}

impl Neg for &Poly {
    type Output = Poly;

    fn neg(self) -> Poly {
        Poly {
            coeffs: self.coeffs.iter().map(|c| (-c).complete()).collect(),
        }
    }
}

impl Neg for Poly {
    type Output = Poly;
    fn neg(mut self) -> Poly {
        self.neg_in_place();
        self
    }
}

impl Add for &Poly {
    type Output = Poly;
    fn add(self, other: &Poly) -> Poly {
        let len = self.coeffs.len().max(other.coeffs.len());
        let mut out = Vec::with_capacity(len);
        for i in 0..len {
            let sum = match (self.coeffs.get(i), other.coeffs.get(i)) {
                (Some(a), Some(b)) => (a + b).complete(),
                (Some(a), None) => a.clone(),
                (None, Some(b)) => b.clone(),
                (None, None) => unreachable!(),
            };
            out.push(sum);
        }
        Poly { coeffs: out }
    }
}

impl Sub for &Poly {
    type Output = Poly;
    fn sub(self, other: &Poly) -> Poly {
        let len = self.coeffs.len().max(other.coeffs.len());
        let mut out = Vec::with_capacity(len);
        for i in 0..len {
            let sum = match (self.coeffs.get(i), other.coeffs.get(i)) {
                (Some(a), Some(b)) => (a - b).complete(),
                (Some(a), None) => a.clone(),
                (None, Some(b)) => -(b.clone()),
                (None, None) => unreachable!(),
            };
            out.push(sum);
        }
        let mut pout = Poly { coeffs: out };
        pout.trim();
        pout
    }
}

//Grade school multiplication algorithm subject to change
impl Mul for &Poly {
    type Output = Poly;
    fn mul(self, other: &Poly) -> Poly {
        if self.is_zero() || other.is_zero() {
            return Poly::zero();
        }
        let mut out = vec![int::zero(); self.coeffs.len() + other.coeffs.len() - 1];
        for (i, a) in self.coeffs.iter().enumerate() {
            if a.is_zero() {
                continue;
            }
            for (j, b) in other.coeffs.iter().enumerate() {
                if !b.is_zero() {
                    out[i + j] += a * b;
                }
            }
        }
        Poly { coeffs: out }
    }
}

impl_binop_variants!(Add, add);
impl_binop_variants!(Sub, sub);
impl_binop_variants!(Mul, mul);

impl fmt::Display for Poly {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_zero() {
            return write!(f, "0");
        }
        let mut first = true;
        for (deg, c) in self.coeffs.iter().enumerate().rev() {
            if c.is_zero() {
                continue;
            }
            let neg = int::sign(c) < 0;
            let mag = if neg { (-c).complete() } else { c.clone() };

            if first {
                if neg {
                    write!(f, "-")?;
                }
                first = false;
            } else if neg {
                write!(f, " - ")?;
            } else {
                write!(f, " + ")?;
            }

            if deg == 0 {
                write!(f, "{mag}")?;
            } else {
                if !int::is_one(&mag) {
                    write!(f, "{mag}")?;
                }
                if deg == 1 {
                    write!(f, "x")?;
                } else {
                    write!(f, "x^{deg}")?;
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trim_and_zero_invariants() {
        let mut p = Poly::from_i64s(&[0, 0, 0]);
        assert_eq!(p, Poly::zero());
        p = Poly::from_i64s(&[1, 0, 0]);
        assert_eq!(p.degree(), Some(0));
    }
}
