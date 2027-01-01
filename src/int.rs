use std::cmp::Ordering;

use rug::ops::Pow;
use rug::{Complete, Integer};

pub type Int = Integer;

#[inline]
pub fn zero() -> Int {
    Int::new()
}

#[inline]
pub fn one() -> Int {
    Int::from(1)
}

#[inline]
pub fn is_zero(x: &Int) -> bool {
    x.is_zero()
}

#[inline]
pub fn is_one(x: &Int) -> bool {
    *x == 1
}

#[inline]
pub fn sign(x: &Int) -> i8 {
    match x.cmp0() {
        Ordering::Equal => 0,
        Ordering::Greater => 1,
        Ordering::Less => -1,
    }
}

#[inline]
pub fn neg(x: &mut Int) {
    *x = -std::mem::take(x)
}

#[inline]
pub fn abs(x: &Int) -> Int {
    x.abs_ref().complete()
}

#[inline]
pub fn gcd(a: &Int, b: &Int) -> Int {
    a.gcd_ref(b).complete()
}

#[inline]
pub fn div_exact(a: &Int, b: &Int) -> Option<Int> {
    if b.is_zero() {
        return None;
    }
    let (q, r) = a.div_rem_ref(b).complete();
    if r.is_zero() { Some(q) } else { None }
}

#[inline]
pub fn div_exact_unchecked(a: &Int, b: &Int) -> Int {
    debug_assert!(!b.is_zero() && a.is_divisible(b));
    a.div_exact_ref(b).complete()
}

#[inline]
pub fn power(a: &Int, b: u32) -> Int {
    a.pow(b).complete()
}

pub(crate) fn ceil_log2(m: &Integer) -> u32 {
    if *m <= 1 {
        return 0;
    }
    let bits = m.significant_bits();
    if m.is_power_of_two() { bits - 1 } else { bits }
}
