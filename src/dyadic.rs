use rug::Complete;
use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Mul, Neg, Sub};

use crate::int::{self, Int};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Dyadic {
    // Every number is mantissa(odd) * 2^exp, with 0 = (0,0)
    mantissa: Int,
    exp: i32,
}

impl Dyadic {
    #[inline]
    pub fn zero() -> Self {
        Self {
            mantissa: int::zero(),
            exp: 0,
        }
    }

    #[inline]
    pub fn one() -> Self {
        Self {
            mantissa: int::one(),
            exp: 0,
        }
    }

    pub fn from_int(n: impl Into<Int>) -> Self {
        Self::new(n, 0)
    }

    pub fn new(m: impl Into<Int>, e: impl Into<i32>) -> Self {
        let mut d = Self {
            mantissa: m.into(),
            exp: e.into(),
        };
        d.normalize();
        d
    }

    pub fn pow2(exp: i32) -> Self {
        Self {
            mantissa: int::one(),
            exp: exp,
        }
    }

    fn normalize(&mut self) {
        match self.mantissa.find_one(0) {
            None => self.exp = 0,
            Some(0) => {}
            Some(ind) => {
                self.mantissa >>= ind;
                let shift = i32::try_from(ind).expect("dyadic exponent overflow");
                self.exp = self
                    .exp
                    .checked_add(shift)
                    .expect("dyadic exponent overflow");
            }
        }
    }

    pub fn is_zero(&self) -> bool {
        self.mantissa.is_zero()
    }

    #[inline]
    pub fn mantissa(&self) -> &Int {
        &self.mantissa
    }

    #[inline]
    pub fn exp(&self) -> i32 {
        self.exp
    }

    #[inline]
    pub fn sign(&self) -> i8 {
        match self.mantissa.cmp0() {
            Ordering::Equal => 0,
            Ordering::Greater => 1,
            Ordering::Less => -1,
        }
    }

    pub fn midpoint(&self, other: &Self) -> Self {
        let mut sum = self + other;
        if !sum.is_zero() {
            sum.exp = sum.exp.checked_sub(1).expect("dyadic exponent overflow");
        }
        sum
    }

    #[inline]
    pub fn is_int(&self) -> bool {
        self.exp >= 0
    }

    pub fn to_int(&self) -> Int {
        assert!(self.is_int());
        self.mantissa.clone() << self.exp
    }

    /// Smallest dyadic `n * 2^exp >= 1 / self`, for nonzero `self`.
    pub fn ceil_reciprocal(&self, exp: i32) -> Self {
        assert!(!self.is_zero(), "cannot take reciprocal of zero");
        let s = -(i64::from(self.exp) + i64::from(exp));
        let n = if s < 0 {
            if self.sign() > 0 {
                int::one()
            } else {
                int::zero()
            }
        } else {
            let shift = u32::try_from(s).expect("dyadic exponent overflow");
            let num = int::one() << shift;
            let (q, _) = num.div_rem_ceil_ref(&self.mantissa).complete();
            q
        };
        Self::new(n, exp)
    }

    /// Largest dyadic `n * 2^exp <= 1 / self`, for nonzero `self`.
    pub fn floor_reciprocal(&self, exp: i32) -> Self {
        assert!(!self.is_zero(), "cannot take reciprocal of zero");
        let s = -(i64::from(self.exp) + i64::from(exp));
        let n = if s < 0 {
            if self.sign() > 0 {
                int::zero()
            } else {
                -int::one()
            }
        } else {
            let shift = u32::try_from(s).expect("dyadic exponent overflow");
            let num = int::one() << shift;
            let (q, _) = num.div_rem_floor_ref(&self.mantissa).complete();
            q
        };
        Self::new(n, exp)
    }
}

impl PartialOrd for Dyadic {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Dyadic {
    fn cmp(&self, other: &Self) -> Ordering {
        let s1 = self.sign();
        let s2 = other.sign();
        if s1 != s2 {
            return s1.cmp(&s2);
        }
        if s1 == 0 {
            return Ordering::Equal;
        }
        let top1 = i64::from(self.mantissa.significant_bits()) + i64::from(self.exp);
        let top2 = i64::from(other.mantissa.significant_bits()) + i64::from(other.exp);
        if top1 != top2 {
            return if s1 > 0 {
                top1.cmp(&top2)
            } else {
                top2.cmp(&top1)
            };
        }

        match self.exp.cmp(&other.exp) {
            Ordering::Equal => self.mantissa.cmp(&other.mantissa),
            Ordering::Greater => {
                let shift = self.exp.abs_diff(other.exp);
                (&self.mantissa << shift).complete().cmp(&other.mantissa)
            }
            Ordering::Less => {
                let shift = other.exp.abs_diff(self.exp);
                self.mantissa.cmp(&(&other.mantissa << shift).complete())
            }
        }
    }
}

macro_rules! impl_binop_variants {
    ($trait:ident, $method:ident) => {
        impl std::ops::$trait<Dyadic> for Dyadic {
            type Output = Dyadic;

            #[inline]
            fn $method(self, rhs: Dyadic) -> Dyadic {
                std::ops::$trait::$method(&self, &rhs)
            }
        }

        impl std::ops::$trait<&Dyadic> for Dyadic {
            type Output = Dyadic;

            #[inline]
            fn $method(self, rhs: &Dyadic) -> Dyadic {
                std::ops::$trait::$method(&self, rhs)
            }
        }

        impl std::ops::$trait<Dyadic> for &Dyadic {
            type Output = Dyadic;

            #[inline]
            fn $method(self, rhs: Dyadic) -> Dyadic {
                std::ops::$trait::$method(self, &rhs)
            }
        }
    };
}

impl Neg for &Dyadic {
    type Output = Dyadic;
    fn neg(self) -> Dyadic {
        Dyadic {
            mantissa: (-&self.mantissa).complete(),
            exp: self.exp,
        }
    }
}

impl Neg for Dyadic {
    type Output = Dyadic;
    fn neg(self) -> Dyadic {
        Dyadic {
            mantissa: -self.mantissa,
            exp: self.exp,
        }
    }
}

impl Add for &Dyadic {
    type Output = Dyadic;
    fn add(self, rhs: &Dyadic) -> Dyadic {
        if self.is_zero() {
            return rhs.clone();
        }
        if rhs.is_zero() {
            return self.clone();
        }
        match self.exp.cmp(&rhs.exp) {
            Ordering::Equal => Dyadic::new((&self.mantissa + &rhs.mantissa).complete(), self.exp),
            Ordering::Greater => {
                let shift = self.exp.abs_diff(rhs.exp);
                Dyadic::new(
                    (&self.mantissa << shift).complete() + &rhs.mantissa,
                    rhs.exp,
                )
            }
            Ordering::Less => {
                let shift = rhs.exp.abs_diff(self.exp);
                Dyadic::new(
                    (&rhs.mantissa << shift).complete() + &self.mantissa,
                    self.exp,
                )
            }
        }
    }
}

impl Sub for &Dyadic {
    type Output = Dyadic;
    fn sub(self, rhs: &Dyadic) -> Dyadic {
        if rhs.is_zero() {
            return self.clone();
        }
        if self.is_zero() {
            return -rhs;
        }
        match self.exp.cmp(&rhs.exp) {
            Ordering::Equal => Dyadic::new((&self.mantissa - &rhs.mantissa).complete(), self.exp),
            Ordering::Greater => {
                let shift = self.exp.abs_diff(rhs.exp);
                Dyadic::new(
                    (&self.mantissa << shift).complete() - &rhs.mantissa,
                    rhs.exp,
                )
            }
            Ordering::Less => {
                let shift = rhs.exp.abs_diff(self.exp);
                Dyadic::new(
                    &self.mantissa - (&rhs.mantissa << shift).complete(),
                    self.exp,
                )
            }
        }
    }
}

impl Mul for &Dyadic {
    type Output = Dyadic;
    fn mul(self, rhs: &Dyadic) -> Dyadic {
        if self.is_zero() || rhs.is_zero() {
            return Dyadic::zero();
        }
        let exp = self
            .exp
            .checked_add(rhs.exp)
            .expect("dyadic exponent overflow");
        Dyadic {
            mantissa: (&self.mantissa * &rhs.mantissa).complete(),
            exp,
        }
    }
}

impl_binop_variants!(Add, add);
impl_binop_variants!(Sub, sub);
impl_binop_variants!(Mul, mul);

impl fmt::Display for Dyadic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.exp == 0 {
            write!(f, "{}", self.mantissa)
        } else if self.exp > 0 {
            let val = (&self.mantissa << (self.exp as u32)).complete();
            write!(f, "{val}")
        } else {
            write!(f, "{} / 2^{}", self.mantissa, self.exp.unsigned_abs())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn neg_add_sub_mul_and_normalize() {
        let a = Dyadic::new(3, -1); // 3/2
        let b = Dyadic::new(5, -2); // 5/4
        let c = Dyadic::new(-3, -1); // -3/2

        assert_eq!(-&a, c);
        assert_eq!(-a.clone(), c);
        assert_eq!(-Dyadic::zero(), Dyadic::zero());

        // Add
        assert_eq!(&a + &b, Dyadic::new(11, -2)); // 11/4
        assert_eq!(&b + &a, Dyadic::new(11, -2));
        assert_eq!(&a + &c, Dyadic::zero()); // cancellation normalizes to (0, 0)
        assert_eq!((&a + &c).exp(), 0);
        assert_eq!(&a + &Dyadic::new(1, -1), Dyadic::from_int(2)); // 3/2 + 1/2 = 2
        assert_eq!(
            &Dyadic::zero() + &Dyadic::pow2(1_000_000),
            Dyadic::pow2(1_000_000)
        );

        // Sub
        assert_eq!(&a - &b, Dyadic::new(1, -2)); // 3/2 - 5/4 = 1/4
        assert_eq!(&b - &a, Dyadic::new(-1, -2)); // 5/4 - 3/2 = -1/4
        assert_eq!(&a - &a, Dyadic::zero());
        assert_eq!((&a - &a).exp(), 0);
        assert_eq!(&Dyadic::zero() - &a, c);
        assert_eq!(&a - &Dyadic::zero(), a);

        // Mul
        assert_eq!(&a * &b, Dyadic::new(15, -3)); // 15/8
        assert_eq!(&a * &c, Dyadic::new(-9, -2)); // -9/4
        assert_eq!(&a * &Dyadic::zero(), Dyadic::zero());
        assert_eq!(&Dyadic::zero() * &a, Dyadic::zero());
        assert_eq!(
            &Dyadic::from_int(6) * &Dyadic::new(1, -1),
            Dyadic::from_int(3)
        );

        // Midpoint
        assert_eq!(a.midpoint(&c), Dyadic::zero());
        assert_eq!(
            Dyadic::from_int(1).midpoint(&Dyadic::from_int(2)),
            Dyadic::new(3, -1)
        );
    }

    #[test]
    fn ordering_comprehensive() {
        let mut vals = vec![
            -Dyadic::pow2(1_000_000),
            Dyadic::new(-100, 0),
            Dyadic::new(-7, -1), // -3.5
            Dyadic::from_int(-3),
            Dyadic::new(-5, -1), // -2.5
            Dyadic::new(-7, -2), // -1.75
            Dyadic::new(-3, -1), // -1.5
            Dyadic::from_int(-1),
            Dyadic::new(-3, -2), // -0.75
            Dyadic::new(-1, -1), // -0.5
            -Dyadic::pow2(-1_000_000),
            Dyadic::zero(),
            Dyadic::pow2(-1_000_000),
            Dyadic::new(1, -2), // 0.25
            Dyadic::new(1, -1), // 0.5
            Dyadic::new(3, -2), // 0.75
            Dyadic::one(),
            Dyadic::new(5, -2), // 1.25
            Dyadic::new(3, -1), // 1.5
            Dyadic::new(7, -2), // 1.75
            Dyadic::from_int(2),
            Dyadic::new(5, -1), // 2.5
            Dyadic::from_int(3),
            Dyadic::pow2(1_000_000),
        ];

        for i in 0..vals.len() {
            for j in 0..vals.len() {
                assert_eq!(
                    vals[i].cmp(&vals[j]),
                    i.cmp(&j),
                    "failed comparing {} and {}",
                    vals[i],
                    vals[j]
                );
            }
        }

        // Verify sorting reversed list restores exact order
        let expected = vals.clone();
        vals.reverse();
        vals.sort();
        assert_eq!(vals, expected);
    }

    #[test]
    fn display_formatting() {
        assert_eq!(Dyadic::zero().to_string(), "0");
        assert_eq!(Dyadic::one().to_string(), "1");
        assert_eq!(Dyadic::from_int(-1).to_string(), "-1");
        assert_eq!(Dyadic::from_int(12).to_string(), "12");
        assert_eq!(Dyadic::from_int(-8).to_string(), "-8");
        assert_eq!(Dyadic::new(3, -1).to_string(), "3 / 2^1");
        assert_eq!(Dyadic::new(-5, -3).to_string(), "-5 / 2^3");
        assert_eq!(Dyadic::pow2(-1000).to_string(), "1 / 2^1000");
        assert_eq!(Dyadic::pow2(10).to_string(), "1024");
    }

    #[test]
    fn ceil_and_floor_reciprocal() {
        // Exact powers of two
        assert_eq!(Dyadic::one().ceil_reciprocal(0), Dyadic::one());
        assert_eq!(Dyadic::one().floor_reciprocal(0), Dyadic::one());
        assert_eq!(Dyadic::pow2(-2).ceil_reciprocal(0), Dyadic::from_int(4));
        assert_eq!(Dyadic::pow2(-2).floor_reciprocal(0), Dyadic::from_int(4));
        assert_eq!((-Dyadic::pow2(-2)).ceil_reciprocal(0), Dyadic::from_int(-4));
        assert_eq!((-Dyadic::pow2(-2)).floor_reciprocal(0), Dyadic::from_int(-4));

        // Positive and negative non-dyadic reciprocals
        let three = Dyadic::from_int(3);
        assert_eq!(three.ceil_reciprocal(-2), Dyadic::new(1, -1)); // 1/2 >= 1/3
        assert_eq!(three.floor_reciprocal(-2), Dyadic::new(1, -2)); // 1/4 <= 1/3

        let neg_three = Dyadic::from_int(-3);
        assert_eq!(neg_three.ceil_reciprocal(-2), Dyadic::new(-1, -2)); // -1/4 >= -1/3
        assert_eq!(neg_three.floor_reciprocal(-2), Dyadic::new(-1, -1)); // -1/2 <= -1/3

        // Coarse grid (s < 0: |1/d| < 2^exp)
        let big = Dyadic::new(3, 10);
        assert_eq!(big.ceil_reciprocal(0), Dyadic::one());
        assert_eq!(big.floor_reciprocal(0), Dyadic::zero());
        let neg_big = -big;
        assert_eq!(neg_big.ceil_reciprocal(0), Dyadic::zero());
        assert_eq!(neg_big.floor_reciprocal(0), Dyadic::from_int(-1));
    }
}
