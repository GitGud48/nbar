use rug::{Assign, Complete};
use std::cell::RefCell;
use std::cmp::Ordering;
use std::ops::{Add, Div, Mul, Neg, Sub};

use crate::dyadic::Dyadic;
use crate::int::{self, Int};
use crate::poly::Poly;

use super::{Interval, RealAlg};

/// Returns `true` if `p(x)` is guaranteed strictly nonzero for all `x ∈ [lo, hi]`
/// via exact centered Mean-Value-Theorem bound: `|p(mid)| > half_width * |p'|(max(|lo|, |hi|))`.
///
/// Used with Rolle's theorem on `sqf.derivative()` to certify uniqueness of a root in `(lo, hi)`
/// in `O(deg)` without constructing a Sturm sequence.
fn poly_nonzero_on_interval(p: &Poly, lo: &Dyadic, hi: &Dyadic) -> bool {
    let Some(d) = p.degree() else {
        return false;
    };
    if d == 0 {
        return true;
    }
    let m = lo.midpoint(hi);
    let r = hi - &m;
    let max_abs = if lo.sign() < 0 {
        let abs_lo = -lo;
        if &abs_lo >= hi { abs_lo } else { hi.clone() }
    } else {
        hi.clone()
    };

    let min_exp = m.exp().min(r.exp()).min(max_abs.exp());
    let k: u32 = if min_exp < 0 {
        min_exp.unsigned_abs()
    } else {
        0
    };
    let scale_to_int = |x: &Dyadic| -> Int {
        if x.is_zero() {
            return int::zero();
        }
        let shift = i64::from(x.exp()) + i64::from(k);
        (x.mantissa() << u32::try_from(shift).expect("dyadic exponent overflow")).complete()
    };
    let m_int = scale_to_int(&m);
    let r_int = scale_to_int(&r);
    let u_int = scale_to_int(&max_abs);

    // Exact integer value V = 2^(k*d) * p(m)
    let coeffs = p.coeffs();
    let mut v = coeffs[d].clone();
    let mut tmp = int::zero();
    let mut shift = 0u32;
    for c in coeffs[..d].iter().rev() {
        v *= &m_int;
        shift += k;
        if !c.is_zero() {
            tmp.assign(c);
            tmp <<= shift;
            v += &tmp;
        }
    }
    if v.is_zero() {
        return false;
    }

    // Exact integer upper bound W = 2^(k*(d-1)) * sum_{j=1..=d} j * |c_j| * max_abs^(j-1)
    let mut w = int::abs(&coeffs[d]) * d;
    shift = 0;
    for j in (1..d).rev() {
        w *= &u_int;
        shift += k;
        if !coeffs[j].is_zero() {
            tmp.assign(coeffs[j].abs_ref());
            tmp *= j;
            tmp <<= shift;
            w += &tmp;
        }
    }

    let bound = r_int * w;
    v.cmp_abs(&bound) == Ordering::Greater
}

/// Squares a nonzero non-rational `RealAlg` using `P(sqrt(y)) * P(-sqrt(y))` (degree `d` instead of `d^2`).
fn square_irrational(a: &RealAlg) -> RealAlg {
    let zero = Dyadic::zero();
    while a.interval().contains(&zero) {
        a.refine();
    }
    if a.interval().is_exact() {
        let d = a.interval().lo.clone();
        return RealAlg::from_dyadic(&d * &d);
    }

    let pa = strip_zero_root(&a.poly);
    let sqf = pa.square_roots_poly().square_free_part();
    if sqf.degree() == Some(1) {
        return RealAlg::from_rational((-&sqf.coeffs()[0]).complete(), sqf.coeffs()[1].clone());
    }
    let dsqf = sqf.derivative();

    loop {
        let (lo, hi) = {
            let iv = a.interval();
            if iv.is_exact() {
                return RealAlg::from_dyadic(&iv.lo * &iv.lo);
            }
            let p1 = &iv.lo * &iv.lo;
            let p2 = &iv.hi * &iv.hi;
            if p1 <= p2 { (p1, p2) } else { (p2, p1) }
        };

        let s_lo = sqf.sign_at_dyadic(&lo);
        let s_hi = sqf.sign_at_dyadic(&hi);
        if s_lo != 0
            && s_hi != 0
            && s_lo != s_hi
            && poly_nonzero_on_interval(&dsqf, &lo, &hi)
        {
            return RealAlg::from_parts(sqf, Interval::open(lo, hi));
        }
        a.refine();
    }
}

#[inline]
fn dyadic_top(d: &Dyadic) -> i64 {
    debug_assert!(!d.is_zero());
    i64::from(d.mantissa().significant_bits()) + i64::from(d.exp())
}

fn dyadic_to_rational(d: &Dyadic) -> (Int, Int) {
    if d.is_zero() {
        return (int::zero(), int::one());
    }
    if d.exp() >= 0 {
        ((d.mantissa() << (d.exp() as u32)).complete(), int::one())
    } else {
        (d.mantissa().clone(), int::one() << d.exp().unsigned_abs())
    }
}

/// Smallest dyadic `n * 2^exp >= d * (num / den)`, for `den > 0`.
pub(super) fn ceil_mul_rational(d: &Dyadic, num: &Int, den: &Int, exp: i32) -> Dyadic {
    debug_assert!(*den > 0);
    if d.is_zero() || num.is_zero() {
        return Dyadic::zero();
    }
    let prod = (d.mantissa() * num).complete();
    let s = i64::from(d.exp()) - i64::from(exp);
    let q = if s >= 0 {
        let shifted = prod << u32::try_from(s).expect("dyadic exponent overflow");
        shifted.div_rem_ceil_ref(den).complete().0
    } else {
        let shifted_den = (den << u32::try_from(-s).expect("dyadic exponent overflow")).complete();
        prod.div_rem_ceil_ref(&shifted_den).complete().0
    };
    Dyadic::new(q, exp)
}

/// Largest dyadic `n * 2^exp <= d * (num / den)`, for `den > 0`.
pub(super) fn floor_mul_rational(d: &Dyadic, num: &Int, den: &Int, exp: i32) -> Dyadic {
    debug_assert!(*den > 0);
    if d.is_zero() || num.is_zero() {
        return Dyadic::zero();
    }
    let prod = (d.mantissa() * num).complete();
    let s = i64::from(d.exp()) - i64::from(exp);
    let q = if s >= 0 {
        let shifted = prod << u32::try_from(s).expect("dyadic exponent overflow");
        shifted.div_rem_floor_ref(den).complete().0
    } else {
        let shifted_den = (den << u32::try_from(-s).expect("dyadic exponent overflow")).complete();
        prod.div_rem_floor_ref(&shifted_den).complete().0
    };
    Dyadic::new(q, exp)
}

fn exact_dyadic_reciprocal(d: &Dyadic) -> RealAlg {
    debug_assert!(!d.is_zero());
    let (num, den) = dyadic_to_rational(d);
    RealAlg::from_rational(den, num)
}

/// Strips a factor of `x` from a square-free polynomial known to have a nonzero root.
fn strip_zero_root(p: &Poly) -> Poly {
    if p.coeffs()[0].is_zero() {
        Poly::from_coeffs(p.coeffs()[1..].iter().cloned())
    } else {
        p.clone()
    }
}

/// Shifts a non-exact `RealAlg` by a rational `num / den` (`den > 0`) without resultants or Sturm.
fn shift_by_rational(a: &RealAlg, num: &Int, den: &Int) -> RealAlg {
    if num.is_zero() {
        return a.clone();
    }
    let (a_lo, a_hi) = {
        let iv = a.interval();
        if iv.is_exact() {
            let (an, ad) = dyadic_to_rational(&iv.lo);
            return RealAlg::from_rational(
                (&an * den).complete() + num * &ad,
                (&ad * den).complete(),
            );
        }
        (iv.lo.clone(), iv.hi.clone())
    };

    let q = a.poly.shift_rational(num, den).primitive_part();

    // Exact dyadic shift: interval shifts directly with zero rounding.
    if den.is_power_of_two() {
        let k = i32::try_from(den.find_one(0).unwrap()).expect("dyadic exponent overflow");
        let shift = Dyadic::new(num.clone(), -k);
        return RealAlg::from_parts(q, Interval::open(&a_lo + &shift, &a_hi + &shift));
    }

    // Non-dyadic rational shift: inner dyadic bounds inside `[a_lo + r, a_hi + r]` contain
    // at most one root of `q`, so no Sturm sequence is needed.
    let w = &a_hi - &a_lo;
    let mut exp = (dyadic_top(&w) - 3).clamp(i64::from(i32::MIN), i64::from(i32::MAX)) as i32;
    let mut step: i32 = 1;
    let iv = loop {
        let r_lo = &a_lo + &ceil_mul_rational(&Dyadic::one(), num, den, exp);
        let r_hi = &a_hi + &floor_mul_rational(&Dyadic::one(), num, den, exp);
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

/// Scales a `RealAlg` by a nonzero rational `num / den` (`den > 0`) without resultants or Sturm.
fn scale_by_rational(a: &RealAlg, num: &Int, den: &Int) -> RealAlg {
    debug_assert!(!num.is_zero() && *den > 0);
    if num == den {
        return a.clone();
    }
    if (-num).complete() == *den {
        return -a;
    }
    let (a_lo, a_hi) = {
        let iv = a.interval();
        if iv.is_exact() {
            let (an, ad) = dyadic_to_rational(&iv.lo);
            return RealAlg::from_rational(&an * num, &ad * den);
        }
        (iv.lo.clone(), iv.hi.clone())
    };

    let q = a.poly.scale_rational(num, den).primitive_part();

    // Exact dyadic scale: interval scales directly with zero rounding.
    if den.is_power_of_two() {
        let k = i32::try_from(den.find_one(0).unwrap()).expect("dyadic exponent overflow");
        let scale = Dyadic::new(num.clone(), -k);
        let iv = if *num > 0 {
            Interval::open(&a_lo * &scale, &a_hi * &scale)
        } else {
            Interval::open(&a_hi * &scale, &a_lo * &scale)
        };
        return RealAlg::from_parts(q, iv);
    }

    // Non-dyadic rational scale: inner dyadic bounds inside `[lo_end * r, hi_end * r]`.
    let (lo_end, hi_end) = if *num > 0 {
        (&a_lo, &a_hi)
    } else {
        (&a_hi, &a_lo)
    };
    let w = &a_hi - &a_lo;
    let mut exp = (dyadic_top(&w) + i64::from(num.significant_bits())
        - i64::from(den.significant_bits())
        - 3)
    .clamp(i64::from(i32::MIN), i64::from(i32::MAX)) as i32;
    let mut step: i32 = 1;
    let iv = loop {
        let r_lo = ceil_mul_rational(lo_end, num, den, exp);
        let r_hi = floor_mul_rational(hi_end, num, den, exp);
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

fn interval_mul_bounds(a: &Interval, b: &Interval) -> (Dyadic, Dyadic) {
    let p1 = &a.lo * &b.lo;
    let p2 = &a.lo * &b.hi;
    let p3 = &a.hi * &b.lo;
    let p4 = &a.hi * &b.hi;
    let (lo1, hi1) = if p1 <= p2 { (p1, p2) } else { (p2, p1) };
    let (lo2, hi2) = if p3 <= p4 { (p3, p4) } else { (p4, p3) };
    (
        if lo1 <= lo2 { lo1 } else { lo2 },
        if hi1 >= hi2 { hi1 } else { hi2 },
    )
}

fn interval_max_abs_top(iv: &Interval) -> i64 {
    match (iv.lo.is_zero(), iv.hi.is_zero()) {
        (true, true) => i64::MIN / 4,
        (true, false) => dyadic_top(&iv.hi),
        (false, true) => dyadic_top(&iv.lo),
        (false, false) => dyadic_top(&iv.lo).max(dyadic_top(&iv.hi)),
    }
}

impl RealAlg {
    /// Extracts `(num, den)` with `den > 0` if `self` is immediately known to be rational
    /// (either exact dyadic or linear defining polynomial).
    fn as_rational(&self) -> Option<(Int, Int)> {
        {
            let iv = self.interval();
            if iv.is_exact() {
                return Some(dyadic_to_rational(&iv.lo));
            }
        }
        if self.poly.degree() == Some(1) {
            let c0 = &self.poly.coeffs()[0];
            let c1 = &self.poly.coeffs()[1];
            return Some(((-c0).complete(), c1.clone()));
        }
        None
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

        if self.poly.degree() == Some(1) {
            let c0 = &self.poly.coeffs()[0];
            let c1 = &self.poly.coeffs()[1];
            // Root is -c0 / c1, so reciprocal is c1 / (-c0).
            return RealAlg::from_rational(c1.clone(), (-c0).complete());
        }

        let mut coeffs = self.poly.coeffs().clone();
        coeffs.reverse();
        let mut q = Poly::from_coeffs(coeffs);
        if q.leading_sign() < 0 {
            q.neg_in_place();
        }

        let width = &hi - &lo;
        let mut exp = (dyadic_top(&width) - dyadic_top(&lo) - dyadic_top(&hi) - 3)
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

impl Neg for &RealAlg {
    type Output = RealAlg;

    fn neg(self) -> RealAlg {
        -self.clone()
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

// p(a)=0 a_i, q(b)=0 b_i, f(x)=Res_y(p(y),q(x-y))=0 \iff p(y) and q(x-y) share a zero, call y=a, p(a)=0, so a is a root of p, and q(x-a)=0, so x-a is a root of q, so x-a_j=b_i x=a_j+b_i

impl Add for &RealAlg {
    type Output = RealAlg;

    fn add(self, other: &RealAlg) -> RealAlg {
        if self.is_zero() {
            return other.clone();
        }
        if other.is_zero() {
            return self.clone();
        }
        if std::ptr::eq(self, other)
            || (self.poly == other.poly
                && !self.interval().disjoint(&other.interval())
                && self == other)
        {
            return scale_by_rational(self, &Int::from(2), &int::one());
        }

        // Exact dyadic + exact dyadic
        {
            let a = self.interval();
            let b = other.interval();
            if a.is_exact() && b.is_exact() {
                return RealAlg::from_dyadic(&a.lo + &b.lo);
            }
        }

        // Rational fast paths (deg 1 or exact dyadic)
        match (self.as_rational(), other.as_rational()) {
            (Some((p1, q1)), Some((p2, q2))) => {
                return RealAlg::from_rational(
                    (&p1 * &q2).complete() + &p2 * &q1,
                    (&q1 * &q2).complete(),
                );
            }
            (Some((p, q)), None) => return shift_by_rational(other, &p, &q),
            (None, Some((p, q))) => return shift_by_rational(self, &p, &q),
            (None, None) => {}
        }

        // Strip any spurious root at 0 (both operands are known nonzero)
        let pa = strip_zero_root(&self.poly);
        let pb = strip_zero_root(&other.poly);
        if pa.degree() == Some(1) {
            let p = (-&pa.coeffs()[0]).complete();
            let q = pa.coeffs()[1].clone();
            return shift_by_rational(other, &p, &q);
        }
        if pb.degree() == Some(1) {
            let p = (-&pb.coeffs()[0]).complete();
            let q = pb.coeffs()[1].clone();
            return shift_by_rational(self, &p, &q);
        }

        // General case: modular BFSS composed sum + modular square-free part + Rolle derivative isolation
        let sqf = Poly::composed_sum(&pa, &pb).square_free_part();
        if sqf.degree() == Some(1) {
            return RealAlg::from_rational(
                (-&sqf.coeffs()[0]).complete(),
                sqf.coeffs()[1].clone(),
            );
        }
        let dsqf = sqf.derivative();
        let zero = Dyadic::zero();

        loop {
            let (lo, hi, refine_mode) = {
                let a = self.interval();
                let b = other.interval();
                let lo = &a.lo + &b.lo;
                let hi = &a.hi + &b.hi;
                let mode = match (a.is_exact(), b.is_exact()) {
                    (true, true) => 0u8,
                    (true, false) => 2,
                    (false, true) => 1,
                    (false, false) => match a.width().cmp(&b.width()) {
                        Ordering::Greater => 1,
                        Ordering::Less => 2,
                        Ordering::Equal => 3,
                    },
                };
                (lo, hi, mode)
            };

            if lo == hi {
                return RealAlg::from_dyadic(lo);
            }

            let s_lo = sqf.sign_at_dyadic(&lo);
            let s_hi = sqf.sign_at_dyadic(&hi);
            if s_lo != 0
                && s_hi != 0
                && s_lo != s_hi
                && poly_nonzero_on_interval(&dsqf, &lo, &hi)
            {
                if lo < zero && zero < hi && sqf.coeffs()[0].is_zero() {
                    return RealAlg::from_int(0);
                }
                return RealAlg::from_parts(sqf, Interval::open(lo, hi));
            }

            match refine_mode {
                1 => self.refine(),
                2 => other.refine(),
                _ => {
                    self.refine();
                    other.refine();
                }
            }
        }
    }
}

impl Sub for &RealAlg {
    type Output = RealAlg;

    fn sub(self, other: &RealAlg) -> RealAlg {
        if other.is_zero() {
            return self.clone();
        }
        if self.is_zero() {
            return -other;
        }
        if std::ptr::eq(self, other) {
            return RealAlg::from_int(0);
        }
        {
            let a = self.interval();
            let b = other.interval();
            if a.is_exact() && b.is_exact() {
                return RealAlg::from_dyadic(&a.lo - &b.lo);
            }
            if !a.disjoint(&b) {
                drop(a);
                drop(b);
                if self == other {
                    return RealAlg::from_int(0);
                }
            }
        }
        match (self.as_rational(), other.as_rational()) {
            (Some((p1, q1)), Some((p2, q2))) => {
                return RealAlg::from_rational(
                    (&p1 * &q2).complete() - &p2 * &q1,
                    (&q1 * &q2).complete(),
                );
            }
            (None, Some((p, q))) => return shift_by_rational(self, &(-p), &q),
            _ => {}
        }
        self + &(-other)
    }
}

impl Mul for &RealAlg {
    type Output = RealAlg;

    fn mul(self, other: &RealAlg) -> RealAlg {
        if self.is_zero() || other.is_zero() {
            return RealAlg::from_int(0);
        }

        // Exact dyadic * exact dyadic
        {
            let a = self.interval();
            let b = other.interval();
            if a.is_exact() && b.is_exact() {
                return RealAlg::from_dyadic(&a.lo * &b.lo);
            }
        }

        // Rational fast paths
        match (self.as_rational(), other.as_rational()) {
            (Some((p1, q1)), Some((p2, q2))) => {
                return RealAlg::from_rational((&p1 * &p2).complete(), (&q1 * &q2).complete());
            }
            (Some((p, q)), None) => return scale_by_rational(other, &p, &q),
            (None, Some((p, q))) => return scale_by_rational(self, &p, &q),
            (None, None) => {}
        }

        // Squaring fast path: P(sqrt(y)) * P(-sqrt(y)) has degree d instead of d^2.
        if std::ptr::eq(self, other)
            || (self.poly == other.poly
                && !self.interval().disjoint(&other.interval())
                && self == other)
        {
            return square_irrational(self);
        }

        // Strip any spurious root at 0 (both operands are known nonzero)
        let pa = strip_zero_root(&self.poly);
        let pb = strip_zero_root(&other.poly);
        if pa.degree() == Some(1) {
            let p = (-&pa.coeffs()[0]).complete();
            let q = pa.coeffs()[1].clone();
            return scale_by_rational(other, &p, &q);
        }
        if pb.degree() == Some(1) {
            let p = (-&pb.coeffs()[0]).complete();
            let q = pb.coeffs()[1].clone();
            return scale_by_rational(self, &p, &q);
        }

        // General case: modular BFSS composed product + modular square-free part + Rolle derivative isolation
        let sqf = Poly::composed_product(&pa, &pb).square_free_part();
        if sqf.degree() == Some(1) {
            return RealAlg::from_rational(
                (-&sqf.coeffs()[0]).complete(),
                sqf.coeffs()[1].clone(),
            );
        }
        let dsqf = sqf.derivative();

        loop {
            let (lo, hi, refine_mode) = {
                let a = self.interval();
                let b = other.interval();
                let (lo, hi) = interval_mul_bounds(&a, &b);
                let mode = match (a.is_exact(), b.is_exact()) {
                    (true, true) => 0u8,
                    (true, false) => 2,
                    (false, true) => 1,
                    (false, false) => {
                        let err_a = dyadic_top(&a.width()) + interval_max_abs_top(&b);
                        let err_b = dyadic_top(&b.width()) + interval_max_abs_top(&a);
                        match err_a.cmp(&err_b) {
                            Ordering::Greater => 1,
                            Ordering::Less => 2,
                            Ordering::Equal => 3,
                        }
                    }
                };
                (lo, hi, mode)
            };

            if lo == hi {
                return RealAlg::from_dyadic(lo);
            }

            let s_lo = sqf.sign_at_dyadic(&lo);
            let s_hi = sqf.sign_at_dyadic(&hi);
            if s_lo != 0
                && s_hi != 0
                && s_lo != s_hi
                && poly_nonzero_on_interval(&dsqf, &lo, &hi)
            {
                return RealAlg::from_parts(sqf, Interval::open(lo, hi));
            }

            match refine_mode {
                1 => self.refine(),
                2 => other.refine(),
                _ => {
                    self.refine();
                    other.refine();
                }
            }
        }
    }
}

impl Div for &RealAlg {
    type Output = RealAlg;

    fn div(self, other: &RealAlg) -> RealAlg {
        assert!(!other.is_zero(), "division by zero");
        if self.is_zero() {
            return RealAlg::from_int(0);
        }
        if std::ptr::eq(self, other) {
            return RealAlg::from_int(1);
        }
        {
            let a = self.interval();
            let b = other.interval();
            if !a.disjoint(&b) {
                drop(a);
                drop(b);
                if self == other {
                    return RealAlg::from_int(1);
                }
            }
        }

        match (self.as_rational(), other.as_rational()) {
            (Some((p1, q1)), Some((p2, q2))) => {
                return RealAlg::from_rational((&p1 * &q2).complete(), (&q1 * &p2).complete());
            }
            (None, Some((p, q))) => {
                let (num, den) = if p < 0 { (-q, -p) } else { (q, p) };
                return scale_by_rational(self, &num, &den);
            }
            (Some((p, q)), None) => {
                return scale_by_rational(&other.reciprocal(), &p, &q);
            }
            (None, None) => {}
        }

        self * &other.reciprocal()
    }
}

macro_rules! impl_binop_variants {
    ($trait:ident, $method:ident) => {
        impl std::ops::$trait<RealAlg> for RealAlg {
            type Output = RealAlg;

            #[inline]
            fn $method(self, rhs: RealAlg) -> RealAlg {
                std::ops::$trait::$method(&self, &rhs)
            }
        }

        impl std::ops::$trait<&RealAlg> for RealAlg {
            type Output = RealAlg;

            #[inline]
            fn $method(self, rhs: &RealAlg) -> RealAlg {
                std::ops::$trait::$method(&self, rhs)
            }
        }

        impl std::ops::$trait<RealAlg> for &RealAlg {
            type Output = RealAlg;

            #[inline]
            fn $method(self, rhs: RealAlg) -> RealAlg {
                std::ops::$trait::$method(self, &rhs)
            }
        }
    };
}

impl_binop_variants!(Add, add);
impl_binop_variants!(Sub, sub);
impl_binop_variants!(Mul, mul);
impl_binop_variants!(Div, div);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly::sturm::tests::mignotte;
    use crate::real_alg::tests::assert_valid_real_alg;
    use crate::real_iso::isolate_real_roots;

    #[test]
    fn real_alg_neg_invariants() {
        for r in [
            RealAlg::from_int(0),
            RealAlg::from_int(5),
            RealAlg::from_int(-7),
            RealAlg::from_dyadic(Dyadic::new(3, -2)),
            RealAlg::from_rational(1, 3),
            isolate_real_roots(&Poly::from_i64s(&[-2, 0, 1]))
                .pop()
                .unwrap(), // sqrt(2)
            isolate_real_roots(&Poly::from_i64s(&[-2, 0, 0, 1]))
                .pop()
                .unwrap(), // cbrt(2) (odd degree!)
        ] {
            let neg = -&r;
            assert_valid_real_alg(&neg);
            assert_eq!(neg.sign(), -r.sign());
            assert_eq!(-neg, r);
            assert_eq!(&r + &(-&r), RealAlg::from_int(0));
        }
    }

    #[test]
    fn real_alg_reciprocal() {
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
            (
                Dyadic::new(3, 100),
                Poly::from_coeffs([-int::one(), Int::from(3) << 100u32]),
            ),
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
        let mignotte_roots = isolate_real_roots(&mignotte(8, 100));
        for r in &mignotte_roots {
            let inv = r.reciprocal();
            assert_valid_real_alg(&inv);
            let inv2 = inv.reciprocal();
            assert_valid_real_alg(&inv2);
            assert_eq!(&inv2, r);
        }

        // Root extremely close to an endpoint (forces multiple grid-refinement steps)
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

    #[test]
    #[should_panic]
    fn real_alg_div_by_zero_panics() {
        let _ = RealAlg::from_int(1) / RealAlg::from_int(0);
    }

    #[test]
    fn real_alg_rational_and_mixed_arithmetic() {
        let half = RealAlg::from_dyadic(Dyadic::new(1, -1));
        let third = RealAlg::from_rational(1, 3);
        let neg_two_fifths = RealAlg::from_rational(-2, 5);
        let sq2 = isolate_real_roots(&Poly::from_i64s(&[-2, 0, 1]))
            .pop()
            .unwrap();

        // Rational + rational, *, -, /
        let sum = &half + &third;
        assert_valid_real_alg(&sum);
        assert_eq!(sum, RealAlg::from_rational(5, 6));

        let diff = &third - &half;
        assert_valid_real_alg(&diff);
        assert_eq!(diff, RealAlg::from_rational(-1, 6));

        let prod = &third * &neg_two_fifths;
        assert_valid_real_alg(&prod);
        assert_eq!(prod, RealAlg::from_rational(-2, 15));

        let quot = &third / &neg_two_fifths;
        assert_valid_real_alg(&quot);
        assert_eq!(quot, RealAlg::from_rational(-5, 6));

        // Irrational shifted/scaled by exact dyadic and non-dyadic rational
        for r in [&half, &third, &neg_two_fifths] {
            let s = &sq2 + r;
            let d = &sq2 - r;
            let m = &sq2 * r;
            let q = &sq2 / r;
            for v in [&s, &d, &m, &q] {
                assert_valid_real_alg(v);
            }
            assert_eq!(&s - r, sq2);
            assert_eq!(&d + r, sq2);
            assert_eq!(&m / r, sq2);
            assert_eq!(&q * r, sq2);
            // Commutativity and reverse subtraction/division
            assert_eq!(r + &sq2, s);
            assert_eq!(r * &sq2, m);
            assert_eq!(&(r - &sq2) + &sq2, *r);
            assert_eq!(&(r / &sq2) * &sq2, *r);
        }

        // Open-interval rational with 0 endpoint scaled by negative rational
        let open_third = RealAlg::from_parts(
            Poly::from_i64s(&[-1, 3]),
            Interval::open(Dyadic::zero(), Dyadic::one()),
        );
        let scaled = &open_third * &neg_two_fifths;
        assert_valid_real_alg(&scaled);
        assert_eq!(scaled, RealAlg::from_rational(-2, 15));
    }

    #[test]
    fn real_alg_irrational_identities_and_field_laws() {
        let sq2_roots = isolate_real_roots(&Poly::from_i64s(&[-2, 0, 1]));
        let sq3_roots = isolate_real_roots(&Poly::from_i64s(&[-3, 0, 1]));
        let sq6_roots = isolate_real_roots(&Poly::from_i64s(&[-6, 0, 1]));
        let cbrt2 = isolate_real_roots(&Poly::from_i64s(&[-2, 0, 0, 1]))
            .pop()
            .unwrap();
        let cbrt4 = isolate_real_roots(&Poly::from_i64s(&[-4, 0, 0, 1]))
            .pop()
            .unwrap();

        let neg_sq2 = &sq2_roots[0];
        let sq2 = &sq2_roots[1];
        let sq3 = &sq3_roots[1];
        let sq6 = &sq6_roots[1];

        // Classic algebraic identities
        // sqrt(2) * sqrt(3) == sqrt(6)
        let p23 = sq2 * sq3;
        assert_valid_real_alg(&p23);
        assert_eq!(&p23, sq6);

        // sqrt(2) * sqrt(2) == 2
        let two = sq2 * sq2;
        assert_valid_real_alg(&two);
        assert_eq!(two, RealAlg::from_int(2));

        // (sqrt(2) + sqrt(3))^2 == 5 + 2*sqrt(6)
        let s23 = sq2 + sq3;
        assert_valid_real_alg(&s23);
        assert_eq!(s23.poly(), &Poly::from_i64s(&[1, 0, -10, 0, 1]));
        let lhs = &s23 * &s23;
        let rhs = RealAlg::from_int(5) + RealAlg::from_int(2) * sq6;
        assert_valid_real_alg(&lhs);
        assert_valid_real_alg(&rhs);
        assert_eq!(lhs, rhs);

        // Rationalizing denominator: 1 / (sqrt(3) - sqrt(2)) == sqrt(3) + sqrt(2)
        let diff = sq3 - sq2;
        assert_valid_real_alg(&diff);
        assert_eq!(RealAlg::from_int(1) / &diff, s23);
        assert_eq!(&diff * &s23, RealAlg::from_int(1));

        // Exact cancellation of distinct-representation equal irrationals:
        // sqrt(2) + (-sqrt(2)) == 0, sqrt(2) - sqrt(2) == 0, (sqrt(2)*sqrt(3)) - sqrt(6) == 0
        assert_eq!(sq2 + neg_sq2, RealAlg::from_int(0));
        assert_eq!(sq2 - sq2, RealAlg::from_int(0));
        assert_eq!(&p23 - sq6, RealAlg::from_int(0));
        assert_eq!(&p23 / sq6, RealAlg::from_int(1));
        assert_eq!(sq2 / sq2, RealAlg::from_int(1));
        // Distinct clone (not pointer-equal)
        assert_eq!(sq2 - &sq2.clone(), RealAlg::from_int(0));
        assert_eq!(sq2 / &sq2.clone(), RealAlg::from_int(1));

        // Cubic roots: cbrt(2) * cbrt(2) == cbrt(4), cbrt(2) * cbrt(4) == 2
        assert_eq!(&cbrt2 * &cbrt2, cbrt4);
        assert_eq!(&cbrt2 * &cbrt4, RealAlg::from_int(2));
        // (cbrt(2) - 1) * (cbrt(4) + cbrt(2) + 1) == 1
        let a = &cbrt2 - RealAlg::from_int(1);
        let b = &cbrt4 + &cbrt2 + RealAlg::from_int(1);
        assert_valid_real_alg(&a);
        assert_valid_real_alg(&b);
        assert_eq!(&a * &b, RealAlg::from_int(1));

        // Distributivity across degree-2 and degree-3 irrationals:
        // cbrt(2) * (sqrt(2) + sqrt(3)) == cbrt(2)*sqrt(2) + cbrt(2)*sqrt(3)
        let dist_l = &cbrt2 * &s23;
        let dist_r = (&cbrt2 * sq2) + (&cbrt2 * sq3);
        assert_valid_real_alg(&dist_l);
        assert_valid_real_alg(&dist_r);
        assert_eq!(dist_l, dist_r);
    }

    #[test]
    fn real_alg_arithmetic_on_reducible_and_mignotte_roots() {
        // Roots from a polynomial containing 0 as another root: x(x^2 - 2)(3x - 1)
        let with_zero = &Poly::x() * &Poly::from_i64s(&[-2, 0, 1]) * &Poly::from_i64s(&[-1, 3]);
        let roots = isolate_real_roots(&with_zero); // [-sqrt(2), 0, 1/3, sqrt(2)]
        assert_eq!(roots.len(), 4);
        let sum_pos = &roots[2] + &roots[3]; // 1/3 + sqrt(2)
        let prod_pos = &roots[2] * &roots[3]; // sqrt(2) / 3
        assert_valid_real_alg(&sum_pos);
        assert_valid_real_alg(&prod_pos);
        assert_eq!(&sum_pos - &roots[2], roots[3]);
        assert_eq!(&prod_pos / &roots[2], roots[3]);
        // Exact cancellation from reducible poly: -sqrt(2) + sqrt(2) == 0
        assert_eq!(&roots[0] + &roots[3], RealAlg::from_int(0));

        // Tightly clustered Mignotte roots (two roots ~1e-10 apart around 1/50!)
        let mig = isolate_real_roots(&mignotte(6, 50));
        assert_eq!(mig.len(), 4);
        // Sum and difference of the two clustered roots near 1/50
        let c_sum = &mig[1] + &mig[2];
        let c_diff = &mig[2] - &mig[1];
        let c_prod = &mig[1] * &mig[2];
        let c_quot = &mig[2] / &mig[1];
        for v in [&c_sum, &c_diff, &c_prod, &c_quot] {
            assert_valid_real_alg(v);
        }
        assert_eq!(c_diff.sign(), 1);
        assert!(c_quot > RealAlg::from_int(1));
        assert_eq!(&c_sum - &mig[1], mig[2]);
        assert_eq!(&c_prod / &mig[1], mig[2]);
    }

    #[test]
    fn real_alg_field_laws_all_ownership_variants_and_high_degree() {
        let sq2 = isolate_real_roots(&Poly::from_i64s(&[-2, 0, 1]))
            .pop()
            .unwrap();
        let sq3 = isolate_real_roots(&Poly::from_i64s(&[-3, 0, 1]))
            .pop()
            .unwrap();
        let sq5 = isolate_real_roots(&Poly::from_i64s(&[-5, 0, 1]))
            .pop()
            .unwrap();
        let cbrt2 = isolate_real_roots(&Poly::from_i64s(&[-2, 0, 0, 1]))
            .pop()
            .unwrap();

        // Exercise all 4 ownership variants (owned/ref) for +, -, *, /
        let s1 = &sq2 + &sq3;
        let s2 = sq2.clone() + &sq3;
        let s3 = &sq2 + sq3.clone();
        let s4 = sq2.clone() + sq3.clone();
        assert_eq!(s1, s2);
        assert_eq!(s2, s3);
        assert_eq!(s3, s4);

        let d1 = &sq3 - &sq2;
        let d2 = sq3.clone() - &sq2;
        let d3 = &sq3 - sq2.clone();
        let d4 = sq3.clone() - sq2.clone();
        assert_eq!(d1, d2);
        assert_eq!(d2, d3);
        assert_eq!(d3, d4);

        let m1 = &sq2 * &sq3;
        let m2 = sq2.clone() * &sq3;
        let m3 = &sq2 * sq3.clone();
        let m4 = sq2.clone() * sq3.clone();
        assert_eq!(m1, m2);
        assert_eq!(m2, m3);
        assert_eq!(m3, m4);

        let q1 = &sq3 / &sq2;
        let q2 = sq3.clone() / &sq2;
        let q3 = &sq3 / sq2.clone();
        let q4 = sq3.clone() / sq2.clone();
        assert_eq!(q1, q2);
        assert_eq!(q2, q3);
        assert_eq!(q3, q4);

        // High-degree tower: cbrt(2) + sqrt(3) + sqrt(5) (degree 12)
        let t1 = &cbrt2 + &sq3; // deg 6
        let t2 = &t1 + &sq5; // deg 12
        assert_valid_real_alg(&t1);
        assert_valid_real_alg(&t2);
        assert_eq!(&t2 - &sq5, t1);
        // Squaring fast path on degree-12 algebraic number keeps degree <= 12
        let t2_sq = &t2 * &t2;
        assert_valid_real_alg(&t2_sq);
        assert!(t2_sq.poly().degree().unwrap() <= 12);
        assert_eq!(t2_sq, &t2 * &t2.clone());
        // Difference of squares: (t1 + sq5)(t1 - sq5) == t1^2 - 5
        let t1_minus_sq5 = &t1 - &sq5;
        assert_eq!(&t2 * &t1_minus_sq5, (&t1 * &t1) - RealAlg::from_int(5));

        // Exhaustive field-law checks over a mixed pool (zero, int, dyadic, rational, quadratic, cubic)
        let pool = [
            RealAlg::from_int(0),
            RealAlg::from_int(-3),
            RealAlg::from_dyadic(Dyadic::new(5, -2)),
            RealAlg::from_rational(-4, 7),
            -&sq2,
            sq3.clone(),
            cbrt2.clone(),
        ];

        for a in &pool {
            // Self-doubling via distinct clone
            assert_eq!(a + &a.clone(), RealAlg::from_int(2) * a);
            for b in &pool {
                let sum = a + b;
                let diff = a - b;
                let prod = a * b;
                assert_valid_real_alg(&sum);
                assert_valid_real_alg(&diff);
                assert_valid_real_alg(&prod);

                assert_eq!(sum, b + a);
                assert_eq!(prod, b * a);
                assert_eq!(&sum - b, *a);
                assert_eq!(&diff + b, *a);
                assert_eq!((a + b) * (a - b), (a * a) - (b * b));

                if !b.is_zero() {
                    let quot = a / b;
                    assert_valid_real_alg(&quot);
                    assert_eq!(&quot * b, *a);
                    assert_eq!(&prod / b, *a);
                }
            }
        }
    }
}
