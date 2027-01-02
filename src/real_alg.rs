use rug::Complete;
use rug::ops::NegAssign;
use std::cell::{Ref, RefCell};
use std::cmp::{Ordering, max, min};
use std::ops::{Add, Mul, Neg, Sub, Div};

use crate::dyadic::Dyadic;
use crate::int;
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

    pub fn from_int(n: impl Into<crate::int::Int>) -> Self {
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

    pub fn reciprocal(&self) -> Self {
        assert!(!self.is_zero(), "Cannot take reciprocal of zero");
        let zero = Dyadic::zero();
        while self.interval().contains(&zero) {
            self.refine();
        }

        let (lo, hi) = {
            let iv = self.interval();
            if iv.is_exact() {
                return exact_dyadic_reciprocal(&iv.lo);
            }
            (iv.lo.clone(), iv.hi.clone())
        };

        let mut coeffs = self.poly.coeffs().clone();
        coeffs.reverse();
        let mut q = Poly::from_coeffs(coeffs);
        if q.leading_sign() < 0 {
            q.neg_in_place();
        }

        let width = &hi - &lo;
        let top = |d: &Dyadic| i64::from(d.mantissa().significant_bits()) + i64::from(d.exp());
        let mut exp = (top(&width) - top(&lo) - top(&hi) - 3)
            .clamp(i64::from(i32::MIN), i64::from(i32::MAX)) as i32;
        let mut step: i32 = 1;

        let iv = loop {
            let r_lo = hi.ceil_reciprocal(exp);
            let r_hi = lo.floor_reciprocal(exp);
            if r_lo <= r_hi {
                let s_lo = q.sign_at_dyadic(&r_lo);
                if s_lo == 0 {
                    break Interval::exact(r_lo);
                }
                let s_hi = q.sign_at_dyadic(&r_hi);
                if s_hi == 0 {
                    break Interval::exact(r_hi);
                }
                if r_lo < r_hi && s_lo != s_hi {
                    break Interval::open(r_lo, r_hi);
                }
            }
            exp = exp.checked_sub(step).expect("dyadic exponent overflow");
            step = step.saturating_mul(2);
        };

        RealAlg::from_parts(q, iv)
    }
}

fn exact_dyadic_reciprocal(d: &Dyadic) -> RealAlg {
    debug_assert!(!d.is_zero());
    let m = d.mantissa();
    let k = d.exp();
    if m.cmp_abs(&int::one()) == Ordering::Equal {
        let neg_k = k.checked_neg().expect("dyadic exponent overflow");
        return RealAlg::from_dyadic(Dyadic::new(m.clone(), neg_k));
    }

    let abs_m = int::abs(m);
    let b = i32::try_from(abs_m.significant_bits()).expect("dyadic exponent overflow");
    let sgn = d.sign();
    let poly = if k >= 0 {
        let c0 = if sgn > 0 { -int::one() } else { int::one() };
        let c1 = (&abs_m << (k as u32)).complete();
        Poly::from_coeffs([c0, c1])
    } else {
        let pow = int::one() << k.unsigned_abs();
        let c0 = if sgn > 0 { -pow } else { pow };
        Poly::from_coeffs([c0, abs_m])
    };

    let exp_lo = (-b).checked_sub(k).expect("dyadic exponent overflow");
    let exp_hi = (-(b - 1)).checked_sub(k).expect("dyadic exponent overflow");
    let iv = if sgn > 0 {
        Interval::open(Dyadic::pow2(exp_lo), Dyadic::pow2(exp_hi))
    } else {
        Interval::open(-Dyadic::pow2(exp_hi), -Dyadic::pow2(exp_lo))
    };
    RealAlg::from_parts(poly, iv)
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

impl Neg for &RealAlg {
    type Output = RealAlg;

    fn neg(self) -> RealAlg {
        let out = self.clone();
        -out
    }
}

impl Neg for RealAlg {
    type Output = RealAlg;
    fn neg(mut self) -> RealAlg {
        self.poly.neg_odd_terms();
        if self.poly.degree().is_some_and(|d| d % 2 == 1) {
            self.poly.neg_in_place();
        }
        let iv = self.interval.into_inner();
        RealAlg {
            poly: self.poly,
            interval: RefCell::new(Interval {
                lo: -iv.hi,
                hi: -iv.lo,
            }),
        }
    }
}

/*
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
*/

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

    #[test]
    fn real_alg_reciprocal() {
        use crate::real_iso::isolate_real_roots;

        // Exact powers of two (positive & negative, positive & negative exponents)
        for (d, expected) in [
            (Dyadic::one(), Dyadic::one()),
            (-Dyadic::one(), -Dyadic::one()),
            (Dyadic::pow2(3), Dyadic::pow2(-3)),
            (-Dyadic::pow2(-5), -Dyadic::pow2(5)),
        ] {
            let r = RealAlg::from_dyadic(d);
            let inv = r.reciprocal();
            assert_valid_real_alg(&inv);
            assert!(inv.interval().is_exact());
            assert_eq!(inv, RealAlg::from_dyadic(expected));
            assert_eq!(inv.reciprocal(), r);
        }

        // Exact non-power-of-two dyadics (positive & negative, int & fractional)
        for (d, expected_poly) in [
            (Dyadic::from_int(3), Poly::from_i64s(&[-1, 3])),
            (Dyadic::from_int(-6), Poly::from_i64s(&[1, 6])),
            (Dyadic::new(-3, -2), Poly::from_i64s(&[4, 3])), // -3/4 -> -4/3
            (Dyadic::new(5, -1), Poly::from_i64s(&[-2, 5])), // 5/2 -> 2/5
            (Dyadic::new(3, 100), Poly::from_coeffs([-int::one(), crate::int::Int::from(3) << 100u32])),
        ] {
            let r = RealAlg::from_dyadic(d);
            let inv = r.reciprocal();
            assert_valid_real_alg(&inv);
            assert_eq!(inv.poly(), &expected_poly);
            assert_eq!(inv.sign(), r.sign());
            let inv2 = inv.reciprocal();
            assert_valid_real_alg(&inv2);
            assert_eq!(inv2, r);
        }

        // Open intervals straddling / touching 0, negative & positive
        let pos_third = RealAlg::from_parts(
            Poly::from_i64s(&[-1, 3]), // 1/3
            Interval::open(Dyadic::zero(), Dyadic::one()),
        );
        let inv_third = pos_third.reciprocal();
        assert_valid_real_alg(&inv_third);
        assert_eq!(inv_third, RealAlg::from_int(3));

        let neg_third = RealAlg::from_parts(
            Poly::from_i64s(&[1, 3]), // -1/3
            Interval::open(Dyadic::from_int(-1), Dyadic::one()),
        );
        let inv_neg_third = neg_third.reciprocal();
        assert_valid_real_alg(&inv_neg_third);
        assert_eq!(inv_neg_third, RealAlg::from_int(-3));

        // Irrational roots (sqrt(2) and -sqrt(2)): 1/sqrt(2) satisfies 2x^2 - 1 = 0
        let sq2_roots = isolate_real_roots(&Poly::from_i64s(&[-2, 0, 1]));
        let inv_sq2_roots = isolate_real_roots(&Poly::from_i64s(&[-1, 0, 2]));
        for (r, expected) in sq2_roots.iter().zip(&inv_sq2_roots) {
            let inv = r.reciprocal();
            assert_valid_real_alg(&inv);
            assert_eq!(&inv, expected);
            assert_eq!(&inv.reciprocal(), r);
        }

        // Polynomial containing 0 as another root (x^3 - x -> roots -1, 0, 1)
        // and multi-root polynomial with exact dyadic root (-3/4)
        let poly_with_zero = Poly::from_i64s(&[0, -1, 0, 1]);
        let roots_with_zero = isolate_real_roots(&poly_with_zero);
        assert_eq!(roots_with_zero[0].reciprocal(), RealAlg::from_int(-1));
        assert_eq!(roots_with_zero[2].reciprocal(), RealAlg::from_int(1));
        assert_valid_real_alg(&roots_with_zero[0].reciprocal());
        assert_valid_real_alg(&roots_with_zero[2].reciprocal());

        // Multi-root polynomial with closely spaced roots: (x - 1)(4x + 3)(2x + 3)(x^2 - 2)
        let multi = &Poly::from_i64s(&[-1, 1])
            * &Poly::from_i64s(&[3, 4])
            * &Poly::from_i64s(&[3, 2])
            * &Poly::from_i64s(&[-2, 0, 1]);
        let multi_roots = isolate_real_roots(&multi);
        for r in &multi_roots {
            let inv = r.reciprocal();
            assert_valid_real_alg(&inv);
            let inv2 = inv.reciprocal();
            assert_valid_real_alg(&inv2);
            assert_eq!(&inv2, r);
        }

        // Tightly clustered Mignotte roots (tests inner-bracket isolation without Sturm)
        let mignotte_roots = isolate_real_roots(&crate::poly::sturm::tests::mignotte(8, 100));
        for r in &mignotte_roots {
            let inv = r.reciprocal();
            assert_valid_real_alg(&inv);
            let inv2 = inv.reciprocal();
            assert_valid_real_alg(&inv2);
            assert_eq!(&inv2, r);
        }

        // Root extremely close to an endpoint (forces multiple grid-refinement steps)
        // 1000001*x - 1000000 = 1 - 1/1000001, inside (0.5, 1)
        let near_edge = RealAlg::from_parts(
            Poly::from_i64s(&[-1_000_000, 1_000_001]),
            Interval::open(Dyadic::new(1, -1), Dyadic::one()),
        );
        let inv_near_edge = near_edge.reciprocal();
        assert_valid_real_alg(&inv_near_edge);
        assert_eq!(inv_near_edge.reciprocal(), near_edge);
    }

    #[test]
    #[should_panic]
    fn real_alg_reciprocal_of_zero_panics() {
        let _ = RealAlg::from_int(0).reciprocal();
    }
}
