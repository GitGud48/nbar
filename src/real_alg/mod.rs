mod arith;

use rug::Complete;
use std::cell::{Ref, RefCell};
use std::cmp::{Ordering, max, min};

use crate::dyadic::Dyadic;
use crate::int::{self, Int};
use crate::poly::Poly;

/// Invariant:
/// - `lo <= hi`
/// - If `lo == hi`, the root is exactly `lo`.
/// - If `lo < hi`, the defining square-free polynomial is non-zero at both `lo` and `hi`
///   and has opposite signs at the endpoints (isolating one unique root in `(lo, hi)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Interval {
    pub lo: Dyadic,
    pub hi: Dyadic,
}

impl Interval {
    pub fn exact(x: Dyadic) -> Self {
        Self {
            lo: x.clone(),
            hi: x,
        }
    }

    pub fn open(lo: Dyadic, hi: Dyadic) -> Self {
        assert!(lo < hi, "open isolating interval requires lo < hi");
        Self { lo, hi }
    }

    pub fn is_exact(&self) -> bool {
        self.lo == self.hi
    }

    pub fn midpoint(&self) -> Dyadic {
        self.lo.midpoint(&self.hi)
    }

    pub fn width(&self) -> Dyadic {
        &self.hi - &self.lo
    }

    pub fn contains(&self, x: &Dyadic) -> bool {
        &self.lo <= x && x <= &self.hi
    }

    pub fn disjoint(&self, other: &Self) -> bool {
        &self.lo >= &other.hi || &self.hi <= &other.lo
    }
}

/// A real algebraic number represented by a square-free primitive defining polynomial (positive leading coeff) and a dyadic isolating interval.
#[derive(Clone, Debug)]
pub struct RealAlg {
    poly: Poly,                  // Primitive and positive leading coefficient
    interval: RefCell<Interval>, // Interior mutability so ordering refinements are preserved
}

impl RealAlg {
    /// Constructs a `RealAlg` from a square-free primitive polynomial and a verified isolating interval.
    pub(crate) fn from_parts(poly: Poly, interval: Interval) -> Self {
        debug_assert!(!poly.is_zero() && poly.degree().unwrap_or(0) >= 1);
        debug_assert!(interval.lo <= interval.hi);
        debug_assert_eq!(poly.content(), 1);
        debug_assert_eq!(poly.leading_sign(), 1);

        if interval.lo == interval.hi {
            debug_assert_eq!(poly.sign_at_dyadic(&interval.lo), 0);
        } else {
            let s_lo = poly.sign_at_dyadic(&interval.lo);
            let s_hi = poly.sign_at_dyadic(&interval.hi);
            debug_assert!(
                s_lo != 0,
                "non-point interval lower bound {:?} is a root of {:?}",
                interval.lo,
                poly,
            );
            debug_assert!(
                s_hi != 0,
                "non-point interval upper bound {:?} is a root of {:?}",
                interval.hi,
                poly,
            );
            debug_assert!(
                s_lo != s_hi,
                "interval ({:?}, {:?}) does not change sign for {:?} (s_lo={s_lo}, s_hi={s_hi})",
                interval.lo,
                interval.hi,
                poly,
            );
        }
        Self {
            poly,
            interval: RefCell::new(interval),
        }
    }

    pub fn from_dyadic(x: Dyadic) -> Self {
        if x.is_int() {
            return Self::from_int(x.to_int());
        }
        let mut coeffs = Vec::new();
        coeffs.push((-x.mantissa()).complete());
        coeffs.push(int::one() >> x.exp());
        let p = Poly::from_coeffs(coeffs);
        Self {
            poly: p,
            interval: RefCell::new(Interval::exact(x)),
        }
    }

    pub fn from_int(n: impl Into<Int>) -> Self {
        let x = n.into();
        let mut coeffs = Vec::new();
        coeffs.push(-x.clone());
        coeffs.push(int::one());
        let p = Poly::from_coeffs(coeffs);
        let d = Dyadic::from_int(x);
        Self {
            poly: p,
            interval: RefCell::new(Interval::exact(d)),
        }
    }

    /// Constructs the exact rational `num / den` (`den != 0`) as a `RealAlg`.
    pub fn from_rational(num: impl Into<Int>, den: impl Into<Int>) -> Self {
        let mut n = num.into();
        let mut d = den.into();
        assert!(!d.is_zero(), "rational denominator cannot be zero");
        if n.is_zero() {
            return Self::from_int(0);
        }
        if d < 0 {
            int::neg(&mut n);
            int::neg(&mut d);
        }
        let g = int::gcd(&n, &d);
        if !int::is_one(&g) {
            n = int::div_exact_unchecked(&n, &g);
            d = int::div_exact_unchecked(&d, &g);
        }

        // Exact dyadic whenever reduced denominator is a power of two.
        if d.is_power_of_two() {
            let k = i32::try_from(d.find_one(0).unwrap()).expect("dyadic exponent overflow");
            let neg_k = k.checked_neg().expect("dyadic exponent overflow");
            return Self::from_dyadic(Dyadic::new(n, neg_k));
        }

        // Non-dyadic rational: `d * x - n` is primitive with positive leading coeff.
        // Choose grid spacing 2^exp <= min(1, |n / d| / 2) so the bracket is tight and excludes 0.
        let exp = (i64::from(n.significant_bits()) - i64::from(d.significant_bits()) - 1)
            .min(0)
            .clamp(i64::from(i32::MIN), i64::from(i32::MAX)) as i32;
        let lo = arith::floor_mul_rational(&Dyadic::one(), &n, &d, exp);
        let hi = arith::ceil_mul_rational(&Dyadic::one(), &n, &d, exp);
        let poly = Poly::from_coeffs([-n, d]);
        Self::from_parts(poly, Interval::open(lo, hi))
    }

    pub fn poly(&self) -> &Poly {
        &self.poly
    }

    pub fn interval(&self) -> Ref<'_, Interval> {
        self.interval.borrow()
    }

    pub fn is_zero(&self) -> bool {
        let zero = &Dyadic::zero();
        self.poly.sign_at_dyadic(zero) == 0 && self.interval().contains(zero)
    }

    /// Halves the isolating interval once. Collapses to an exact interval if the midpoint is the root.
    pub fn refine(&self) {
        if self.interval().lo == self.interval().hi {
            return;
        }
        let m = self.interval().midpoint();
        let s1 = self.poly.sign_at_dyadic(&self.interval().lo);
        let s2 = self.poly.sign_at_dyadic(&m);
        if s2 == 0 {
            self.interval.borrow_mut().lo = m.clone();
            self.interval.borrow_mut().hi = m;
            return;
        }
        if s1 != s2 {
            self.interval.borrow_mut().hi = m;
            return;
        }
        self.interval.borrow_mut().lo = m;
    }

    /// Refines until interval.width() <= 2^max_exp (or exact).
    pub fn refine_to_exp(&self, max_exp: i32) {
        let b = Dyadic::pow2(max_exp);
        while self.interval().width() > b {
            self.refine();
        }
    }

    /// Exact sign (`-1`, `0`, or `1`) of this real algebraic number.
    pub fn sign(&self) -> i8 {
        if self.interval().lo > Dyadic::zero() {
            return 1;
        } else if self.interval().hi < Dyadic::zero() {
            return -1;
        }
        let s1 = self.poly.sign_at_dyadic(&self.interval().lo);
        let s2 = self.poly.sign_at_dyadic(&Dyadic::zero());
        if s2 == 0 {
            return 0;
        } else if s1 != s2 {
            return -1;
        }
        1
    }
}

impl PartialEq for RealAlg {
    fn eq(&self, other: &Self) -> bool {
        let a = self.interval();
        let b = other.interval();
        if a.is_exact() && b.is_exact() {
            return a.lo == b.lo;
        }
        if a.disjoint(&b) {
            return false;
        }
        if a.is_exact() {
            return other.poly.sign_at_dyadic(&a.lo) == 0;
        }
        if b.is_exact() {
            return self.poly.sign_at_dyadic(&b.lo) == 0;
        }
        let g = if self.poly == other.poly {
            self.poly.clone()
        } else {
            Poly::gcd(&self.poly, &other.poly)
        };
        let s_lo = g.sign_at_dyadic(max(&a.lo, &b.lo));
        let s_hi = g.sign_at_dyadic(min(&a.hi, &b.hi));
        s_lo != s_hi
    }
}

impl Eq for RealAlg {}

impl PartialOrd for RealAlg {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for RealAlg {
    fn cmp(&self, other: &Self) -> Ordering {
        {
            let a = self.interval();
            let b = other.interval();
            if a.is_exact() && b.is_exact() {
                return a.lo.cmp(&b.lo);
            }
            if a.disjoint(&b) {
                return if a.hi <= b.lo {
                    Ordering::Less
                } else {
                    Ordering::Greater
                };
            }
        }
        if self == other {
            return Ordering::Equal;
        }
        while !self.interval().disjoint(&other.interval()) {
            self.refine();
            other.refine();
        }
        if self.interval().hi <= other.interval().lo {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::poly::SturmSeq;

    pub(crate) fn assert_valid_real_alg(r: &RealAlg) {
        let p = r.poly();
        assert!(!p.is_zero(), "defining polynomial must be nonzero");
        assert!(
            p.degree().is_some_and(|d| d >= 1),
            "defining polynomial {p} must have degree >= 1"
        );
        assert_eq!(p.content(), 1, "defining polynomial {p} must be primitive");
        assert_eq!(
            p.leading_sign(),
            1,
            "defining polynomial {p} must have positive leading coeff"
        );
        assert!(
            p.is_square_free(),
            "defining polynomial {p} must be square-free"
        );

        let iv = r.interval();
        assert!(iv.lo <= iv.hi, "interval requires lo <= hi, got {iv:?}");
        if iv.is_exact() {
            assert_eq!(
                p.sign_at_dyadic(&iv.lo),
                0,
                "exact interval {} must be a root of {p}",
                iv.lo
            );
        } else {
            let s_lo = p.sign_at_dyadic(&iv.lo);
            let s_hi = p.sign_at_dyadic(&iv.hi);
            assert!(
                s_lo != 0 && s_hi != 0 && s_lo != s_hi,
                "open isolating interval ({}, {}) must have opposite nonzero signs for {p} (got {s_lo}, {s_hi})",
                iv.lo,
                iv.hi
            );
            let sturm = SturmSeq::new(p);
            assert_eq!(
                sturm.count_roots_half_open(&iv.lo, &iv.hi),
                1,
                "open isolating interval ({}, {}) must contain exactly one root of {p}",
                iv.lo,
                iv.hi
            );
        }
    }

    #[test]
    fn real_alg_constructors_sign_and_refinement() {
        // from_int invariants and sign
        for n in [-17i64, -1, 0, 1, 5] {
            let r = RealAlg::from_int(n);
            assert_valid_real_alg(&r);
            assert!(r.interval().is_exact());
            assert_eq!(r.interval().lo, Dyadic::from_int(n));
            assert_eq!(r.sign(), n.signum() as i8);
        }

        // from_dyadic invariants and sign (zero, integers, positive exp, negative exp)
        let dyadics = [
            Dyadic::new(-7, -4), // -7/16
            Dyadic::new(-5, -2), // -5/4
            Dyadic::from_int(-8),
            Dyadic::from_int(-1),
            Dyadic::zero(),
            Dyadic::one(),
            Dyadic::new(3, -1), // 3/2
            Dyadic::pow2(3),    // 8
        ];
        for d in dyadics {
            let r = RealAlg::from_dyadic(d.clone());
            assert_valid_real_alg(&r);
            assert!(r.interval().is_exact());
            assert_eq!(r.interval().lo, d);
            assert_eq!(r.sign(), d.sign());
        }

        // from_rational invariants (zero, negative den, power-of-2 den, non-dyadic, unreduced)
        for (n, d, expected_sign) in [
            (0i64, 5i64, 0i8),
            (6, 4, 1),
            (-6, -4, 1),
            (5, -8, -1),
            (1, 3, 1),
            (-7, 6, -1),
            (100, 3, 1),
            (1, -1000, -1),
        ] {
            let r = RealAlg::from_rational(n, d);
            assert_valid_real_alg(&r);
            assert_eq!(r.sign(), expected_sign);
        }

        // sign() on open intervals straddling 0
        let pos_straddle = RealAlg::from_parts(
            Poly::from_i64s(&[-1, 3]), // 3x - 1 -> +1/3
            Interval::open(Dyadic::from_int(-1), Dyadic::one()),
        );
        let neg_straddle = RealAlg::from_parts(
            Poly::from_i64s(&[1, 3]), // 3x + 1 -> -1/3
            Interval::open(Dyadic::from_int(-1), Dyadic::one()),
        );
        let zero_straddle = RealAlg::from_parts(
            Poly::x(), // x -> 0
            Interval::open(Dyadic::from_int(-1), Dyadic::one()),
        );
        assert_eq!(pos_straddle.sign(), 1);
        assert_eq!(neg_straddle.sign(), -1);
        assert_eq!(zero_straddle.sign(), 0);

        // Refinement shrinks open interval and collapses exact midpoint
        let exact_mid = RealAlg::from_parts(
            Poly::from_i64s(&[-1, 2]), // 2x - 1 -> 1/2
            Interval::open(Dyadic::zero(), Dyadic::one()),
        );
        exact_mid.refine();
        assert!(exact_mid.interval().is_exact());
        assert_eq!(exact_mid.interval().lo, Dyadic::new(1, -1));
        exact_mid.refine(); // refining an exact interval is a no-op
        assert!(exact_mid.interval().is_exact());

        let sq2 = RealAlg::from_parts(
            Poly::from_i64s(&[-2, 0, 1]),
            Interval::open(Dyadic::one(), Dyadic::from_int(2)),
        );
        sq2.refine_to_exp(-15);
        assert_valid_real_alg(&sq2);
        assert!(sq2.interval().width() <= Dyadic::pow2(-15));
    }
}
