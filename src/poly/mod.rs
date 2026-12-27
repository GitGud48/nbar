mod div;

use std::fmt;
use std::ops::{Add,Mul,Neg,Sub};

use crate::int::{self, Int, zero};
use rug::Complete;

#[derive(Debug,Clone,PartialEq,Eq,Hash,Default)]
pub struct Poly{
    coeffs: Vec<Int>,
}

impl Poly{
    #[inline]
    pub fn zero() -> Self {
        Self { coeffs: Vec::new() }
    }

    #[inline]
    pub fn one() -> Self {
        Self { coeffs: vec![int::one()] }
    }

    #[inline]
    pub fn constant(c: Int) -> Self {
        Self { coeffs: vec![c]}
    }

    #[inline]
    pub fn x() -> Self {
        Self { coeffs: vec![int::zero(), int::one()]}
    }

    #[inline]
    pub fn from_i64s(coeffs:&[i64]) -> Self {
        Self::from_coeffs(coeffs.iter().copied().map(Int::from).collect())
    }

    pub fn trim(&mut self) {
        while self.coeffs.last().is_some_and(int::is_zero){
            self.coeffs.pop();
        }
    }

    pub fn from_coeffs(coeffs: Vec<Int>) -> Self {
        let mut p = Self { coeffs };
        p.trim();
        p
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.coeffs.is_empty()
    }

    #[inline]
    pub fn is_one(&self) -> bool {
        self.coeffs.len()==1 && self.coeffs[0]==1
    }

    #[inline]
    pub fn coeffs(&self) -> &Vec<Int> {
        &self.coeffs
    }

    #[inline]
    pub fn coeff(&self, i:usize) -> Option<&Int> {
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

    pub fn scalar_mul(&self, c:&Int) -> Self {
        if self.is_zero() || c.is_zero() {
            return Self::zero();
        }
        Self { coeffs: self.coeffs.iter().map(|a| (a*c).complete()).collect() }
    }

    pub fn scalar_div_exact(&self, c:&Int) -> Option<Self> {
        if c.is_zero() {
            return None;
        }
        else if self.is_zero() {
            return Some(Self::zero());
        }
        let mut out = Vec::with_capacity(self.coeffs.len());
        for a in &self.coeffs {
            out.push(int::div_exact(a,c)?);
        }
        Some(Self { coeffs : out })
    }

    pub fn scalar_div_exact_unchecked(&self, c:&Int) -> Self {
        debug_assert!(!c.is_zero(), "division by zero");
        Self {
            coeffs: self.coeffs.iter().map(|a| {
            int::div_exact_unchecked(a, c)
            }
            ).collect(),
        }
    }

    pub fn shift_left(&self, k: usize) -> Self {
        if self.is_zero() || k == 0 {
            return self.clone()
        }
        let mut out = Vec::with_capacity(self.coeffs.len()+k);
        out.resize_with(k,int::zero);
        out.extend(self.coeffs.iter().cloned());
        Self { coeffs: out }
    }

    pub fn derivative(&self) -> Self {
        if self.coeffs.len() <= 1 {
            return Self::zero()
        }
        let mut out = Vec::with_capacity(self.coeffs.len()-1);
        for i in 1..self.coeffs.len() {
            out.push((&self.coeffs[i]*i).complete());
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
}