mod div;

use std::fmt;
use std::ops::{Add,Mul,Neg,Sub};

use crate::int::{self, Int};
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
    pub fn leading_sign(&self) -> Option<&Int> {
        self.
    }

    #[inline]
    pub fn degree(&self) -> Option<usize> {
        self.coeffs.len().checked_sub(1)
    }


}