use rug::Complete;
use std::cell::{Ref, RefCell};
use std::cmp::Ordering;
use std::collections::VecDeque;

use crate::dyadic::Dyadic;
use crate::int::{self, Int};
use crate::poly::Poly;
use std::cmp::{max, min};

#[derive(Clone, Debug)]
pub struct SturmSeq {
    terms: Vec<Poly>,
}

fn next_psi(prev_gamma: &Int, prev_psi: &Int, prev_d: u32) -> Int {
    debug_assert!(prev_d >= 1);
    if prev_d == 1 {
        prev_gamma.clone()
    } else {
        int::div_exact_unchecked(
            &int::power(prev_gamma, prev_d),
            &int::power(prev_psi, prev_d - 1),
        )
    }
}

fn sturm_signed(mut beta_abs: Int, gamma_sign: i8, d: u32) -> Int {
    if !(gamma_sign < 0 && d % 2 == 0) {
        int::neg(&mut beta_abs);
    }
    beta_abs
}

fn divide_out_common_factor(terms: &mut [Poly]) {
    let Some(last) = terms.last() else {
        return;
    };
    if last.degree().unwrap_or(0) == 0 {
        return;
    }
    debug_assert_eq!(last.content(), 1);
    let gcd = if last.leading_sign() < 0 {
        -last
    } else {
        last.clone()
    };
    for term in terms {
        *term = term
            .div_exact(&gcd)
            .expect("last Sturm term must divide all preceding terms");
    }
}

impl SturmSeq {
    pub fn new(poly: &Poly) -> Self {
        if poly.is_zero() {
            return Self { terms: Vec::new() };
        }

        let mut prev = poly.div_content();
        if prev.degree().unwrap() == 0 {
            return Self { terms: vec![prev] };
        }

        let mut curr = prev.derivative().div_content();
        let mut terms = Vec::with_capacity(prev.degree().unwrap() + 1);
        terms.push(prev.clone());
        terms.push(curr.clone());

        let mut prev_step: Option<(Int, u32)> = None;
        let mut psi = int::one();

        while curr.degree().unwrap() > 0 {
            let d = (prev.degree().unwrap() - curr.degree().unwrap()) as u32;
            let rem = prev.pseudo_rem(&curr);
            if rem.is_zero() {
                break;
            }

            let beta_abs = match &prev_step {
                None => int::one(),
                Some((prev_gamma, prev_d)) => {
                    psi = next_psi(prev_gamma, &psi, *prev_d);
                    int::power(&psi, d) * prev_gamma
                }
            };
            let beta = sturm_signed(beta_abs, curr.leading_sign(), d);
            let next = rem.scalar_div_exact_unchecked(&beta);
            terms.push(next.div_content());

            prev_step = Some((int::abs(curr.leading_coeff().unwrap()), d));
            prev = curr;
            curr = next;
        }

        divide_out_common_factor(&mut terms);
        Self { terms }
    }

    pub fn terms(&self) -> &[Poly] {
        &self.terms
    }

    fn sign_variations(&self, sign_of: impl Fn(&Poly) -> i8) -> usize {
        let mut n = 0;
        let mut prev: i8 = 0;

        for term in &self.terms {
            let curr = sign_of(term);

            if curr == 0 {
                continue;
            }
            if prev != 0 && curr != prev {
                n += 1;
            }
            prev = curr;
        }

        n
    }

    pub fn sign_variations_at_neg_inf(&self) -> usize {
        self.sign_variations(|a| a.sign_at_neg_inf())
    }

    pub fn sign_variations_at(&self, x: &Dyadic) -> usize {
        self.sign_variations(|a| a.sign_at_dyadic(x))
    }

    pub fn sign_variations_at_pos_inf(&self) -> usize {
        self.sign_variations(|a| a.sign_at_pos_inf())
    }

    /// Number of distinct real roots on (-\infty, +\infty)
    pub fn total_real_roots(&self) -> usize {
        self.sign_variations_at_neg_inf() - self.sign_variations_at_pos_inf()
    }

    /// Number of distinct real roots in the half-open interval `(lo, hi]`
    pub fn count_roots_half_open(&self, lo: &Dyadic, hi: &Dyadic) -> usize {
        self.sign_variations_at(lo) - self.sign_variations_at(hi)
    }
}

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
        !(self.hi >= other.lo && other.hi >= self.lo)
    }
}

/// A real algebraic number represented by a square-free primitive defining polynomial (positive leading coeff) and a dyadic isolating interval.
#[derive(Clone, Debug)]
pub struct RealAlg {
    poly: Poly,                  // Primitive and positive leading coefficient
    interval: RefCell<Interval>, // This is so we can always make a mutable reference so that when we do ordering and we refine we don't lose our refinements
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
            self.interval.borrow_mut().hi = m; // GODAMNNNN I WISH I COULD WRITE l=r=m
            return;
        }
        if s1 != s2 {
            self.interval.borrow_mut().hi = m;
            return;
        }
        self.interval.borrow_mut().lo = m;
        return;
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

/// Isolates all distinct real roots of `poly` in strictly ascending order.
///
/// Handles square-free reduction, Cauchy bound `[-B, B]`, exact dyadic midpoint hits,
/// and recursive Sturm bisection.
pub fn isolate_real_roots(poly: &Poly) -> Vec<RealAlg> {
    assert!(
        !poly.is_zero(),
        "All real roots of the zero polynomial is unfortunately not representable in a vector"
    );
    let s = SturmSeq::new(&poly.primitive_part());
    if s.total_real_roots() == 0 {
        return Vec::new();
    }
    let p = s.terms[0].clone();
    let b = -p.cauchy_root_bound().unwrap();
    let mut intervals = VecDeque::new();
    let mut out = Vec::new();
    // (lo, v_lo, s_lo, hi, v_hi, s_hi)
    intervals.push_back((
        b.clone(),
        s.sign_variations_at_neg_inf(),
        p.sign_at_neg_inf(),
        -b,
        s.sign_variations_at_pos_inf(),
        p.sign_at_pos_inf(),
    ));
    while let Some((lo, v_lo, s_lo, hi, v_hi, s_hi)) = intervals.pop_front() {
        if lo == hi {
            out.push(RealAlg::from_parts(p.clone(), Interval::exact(lo)));
            continue;
        }
        let c = v_lo - v_hi;
        match c {
            0 => continue,
            1 => {
                if s_lo != 0 && s_hi != 0 {
                    out.push(RealAlg::from_parts(p.clone(), Interval::open(lo, hi)));
                    continue;
                }
                if s_hi == 0 {
                    continue;
                }
            }
            _ => {}
        }
        let m = lo.midpoint(&hi);
        let s_m = p.sign_at_dyadic(&m);
        let v_m = s.sign_variations_at(&m);
        intervals.push_front((m.clone(), v_m, s_m, hi, v_hi, s_hi));
        if s_m == 0 {
            intervals.push_front((m.clone(), 0, 0, m.clone(), 0, 0));
        }
        intervals.push_front((lo, v_lo, s_lo, m, v_m, s_m));
    }
    out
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
mod tests {
    use super::*;
    use rand::rngs::StdRng;
    use rand::{RngExt, SeedableRng};

    /// Naive sign-preserving primitive Sturm remainder of `a` modulo `b`.
    fn primitive_sturm_rem(a: &Poly, b: &Poly) -> Poly {
        let r = a.pseudo_rem(b);
        if r.is_zero() {
            return r;
        }
        let delta = a.degree().unwrap() - b.degree().unwrap();
        let mut next = r.div_content();
        if !(b.leading_sign() < 0 && delta % 2 == 0) {
            next.neg_in_place();
        }
        next
    }

    /// Independent naive primitive PRS oracle for `SturmSeq::new`.
    fn primitive_sturm_oracle(poly: &Poly) -> Vec<Poly> {
        if poly.is_zero() {
            return Vec::new();
        }
        let p0 = poly.div_content();
        if p0.degree().unwrap() == 0 {
            return vec![p0];
        }
        let mut seq = vec![p0.clone(), p0.derivative().div_content()];
        loop {
            let b = seq.last().unwrap();
            if b.degree().unwrap() == 0 {
                break;
            }
            let a = &seq[seq.len() - 2];
            let next = primitive_sturm_rem(a, b);
            if next.is_zero() {
                break;
            }
            seq.push(next);
        }
        let last = seq.last().unwrap();
        if last.degree().unwrap() > 0 {
            let gcd = last.primitive_part();
            for t in &mut seq {
                *t = t.div_exact(&gcd).unwrap();
            }
        }
        seq
    }

    fn assert_sturm_invariants(poly: &Poly, seq: &SturmSeq) {
        let terms = seq.terms();
        assert_eq!(
            terms,
            primitive_sturm_oracle(poly).as_slice(),
            "mismatch with primitive PRS oracle for {poly}"
        );

        if poly.is_zero() {
            assert!(terms.is_empty());
            return;
        }

        // Nonzero, primitive, strictly decreasing degrees, ending in +-1
        for (i, t) in terms.iter().enumerate() {
            assert!(!t.is_zero(), "term {i} must be nonzero for {poly}");
            assert_eq!(t.content(), 1, "term {i} ({t}) must be primitive");
            if i > 0 {
                assert!(
                    terms[i - 1].degree().unwrap() > t.degree().unwrap(),
                    "degrees must strictly decrease"
                );
            }
        }
        assert_eq!(
            terms.last().unwrap().degree(),
            Some(0),
            "final Sturm term must be a nonzero constant (+-1)"
        );
        assert_eq!(terms[0].leading_sign(), poly.leading_sign());
        assert_eq!(terms[0].primitive_part(), poly.square_free_part());

        // Algebraic Sturm sign relation: c * p_{i-1} = q * p_i - d * p_{i+1} with c, d > 0
        for w in terms.windows(3) {
            let (a, b, c) = (&w[0], &w[1], &w[2]);
            assert_eq!(
                c,
                &primitive_sturm_rem(a, b),
                "Sturm sign relation failed for ({a}, {b}, {c})"
            );
        }
    }

    fn wilkinson(n: i64) -> Poly {
        let mut p = Poly::one();
        for k in 1..=n {
            p = &p * &Poly::from_i64s(&[-k, 1]);
        }
        p
    }

    fn mignotte(n: usize, a: i64) -> Poly {
        // x^n - (a*x - 1)^2 = x^n - a^2*x^2 + 2*a*x - 1
        let mut coeffs = vec![0i64; n + 1];
        coeffs[0] = -1;
        coeffs[1] = 2 * a;
        coeffs[2] = -a * a;
        coeffs[n] = 1;
        Poly::from_i64s(&coeffs)
    }

    #[test]
    fn sturm_new_zero_constant_and_linear() {
        let z = SturmSeq::new(&Poly::zero());
        assert!(z.terms().is_empty());

        for c in [1i64, -1, 7, -42] {
            let p = Poly::constant(c);
            let s = SturmSeq::new(&p);
            assert_sturm_invariants(&p, &s);
            assert_eq!(s.terms(), &[Poly::constant(c.signum())]);
            assert_eq!(s.total_real_roots(), 0);
        }

        for p in [
            Poly::from_i64s(&[-4, 6]), // 6x - 4
            Poly::from_i64s(&[4, -6]), // -6x + 4
        ] {
            let s = SturmSeq::new(&p);
            assert_sturm_invariants(&p, &s);
            assert_eq!(s.total_real_roots(), 1);
        }
    }

    #[test]
    fn sturm_new_non_normal_negative_lc_sign_preservation() {
        // x^4 + x - 1: p2 = -3x + 4 has negative lc and delta = deg(p1) - deg(p2) = 3 - 1 = 2 (even!)
        // Naive `-pseudo_rem` flips the sign of p3 and reports 0 real roots instead of 2.
        let p = Poly::from_i64s(&[-1, 1, 0, 0, 1]);
        let s = SturmSeq::new(&p);
        assert_sturm_invariants(&p, &s);
        assert_eq!(
            s.terms(),
            &[
                Poly::from_i64s(&[-1, 1, 0, 0, 1]),
                Poly::from_i64s(&[1, 0, 0, 4]),
                Poly::from_i64s(&[4, -3]),
                Poly::constant(-1),
            ]
        );
        assert_eq!(s.total_real_roots(), 2);

        // Negated polynomial preserves all root counts
        let neg_p = -&p;
        let neg_s = SturmSeq::new(&neg_p);
        assert_sturm_invariants(&neg_p, &neg_s);
        assert_eq!(neg_s.total_real_roots(), 2);

        // Higher even-delta non-normal jumps
        let cases = [
            (Poly::from_i64s(&[-1, 1, 0, 0, 0, 0, 1]), 2), // x^6 + x - 1
            (Poly::from_i64s(&[-1, 0, 1, 0, 0, 0, 1]), 2), // x^6 + x^2 - 1
            (Poly::from_i64s(&[1, 1, 0, 0, 0, 1]), 1),     // x^5 + x + 1
            (Poly::from_i64s(&[-1, 0, 0, 1, 0, 0, 0, 1]), 1), // x^7 + x^3 - 1
        ];
        for (poly, expected_roots) in cases {
            for variant in [poly.clone(), -&poly, poly.scalar_mul(&Int::from(-6))] {
                let seq = SturmSeq::new(&variant);
                assert_sturm_invariants(&variant, &seq);
                assert_eq!(
                    seq.total_real_roots(),
                    expected_roots,
                    "wrong real root count for {variant}"
                );
            }
        }
    }

    #[test]
    fn sturm_new_non_square_free_and_endpoint_roots() {
        // x^2 (x - 1) = x^3 - x^2: distinct real roots 0 (mult 2) and 1 (mult 1)
        let p = Poly::from_i64s(&[0, 0, -1, 1]);
        let s = SturmSeq::new(&p);
        assert_sturm_invariants(&p, &s);
        assert_eq!(s.total_real_roots(), 2);
        // Half-open (lo, hi] counts must work even when lo or hi is a multiple root!
        assert_eq!(
            s.count_roots_half_open(&Dyadic::from_int(-1), &Dyadic::zero()),
            1
        );
        assert_eq!(
            s.count_roots_half_open(&Dyadic::zero(), &Dyadic::new(1, -1)),
            0
        );
        assert_eq!(s.count_roots_half_open(&Dyadic::zero(), &Dyadic::one()), 1);
        assert_eq!(
            s.count_roots_half_open(&Dyadic::one(), &Dyadic::from_int(2)),
            0
        );

        // Pure repeated real and complex factors with negative signs and non-unit contents
        let cases = [
            (Poly::from_i64s(&[-1, 1]).pow(2), 1),
            (-Poly::from_i64s(&[-1, 1]).pow(2), 1),
            (
                Poly::from_i64s(&[-3, 2]).pow(4).scalar_mul(&Int::from(-6)),
                1,
            ),
            (Poly::from_i64s(&[1, 0, 1]).pow(2), 0), // (x^2 + 1)^2
            (
                &Poly::from_i64s(&[-1, 1]).pow(3)
                    * &Poly::from_i64s(&[2, 1]).pow(2)
                    * &Poly::from_i64s(&[1, 0, 1]).pow(2),
                2,
            ),
        ];
        for (poly, expected_roots) in cases {
            let seq = SturmSeq::new(&poly);
            assert_sturm_invariants(&poly, &seq);
            assert_eq!(
                seq.total_real_roots(),
                expected_roots,
                "wrong distinct real root count for {poly}"
            );
        }
    }

    #[test]
    fn sturm_new_wilkinson_and_mignotte() {
        for n in [10i64, 15, 20] {
            let w = wilkinson(n);
            let s = SturmSeq::new(&w);
            assert_sturm_invariants(&w, &s);
            assert_eq!(s.total_real_roots(), n as usize);
        }

        // Even-degree Mignotte polynomials have 4 distinct real roots
        // (two very close near 1/a, one negative near -a^(2/(n-2)), one positive)
        for n in [10usize, 14, 20] {
            let m = mignotte(n, 100);
            let s = SturmSeq::new(&m);
            assert_sturm_invariants(&m, &s);
            assert_eq!(s.total_real_roots(), 4);
        }
    }

    #[test]
    fn sturm_new_randomized_differential() {
        let mut rng = StdRng::seed_from_u64(0x5708_0001);
        let random_poly = |rng: &mut StdRng, max_deg: usize, bound: i64, zero_pct: u8| -> Poly {
            let len = rng.random_range(0..=max_deg + 1);
            let mut coeffs = Vec::with_capacity(len);
            for _ in 0..len {
                if rng.random_range(0..100u8) < zero_pct {
                    coeffs.push(0);
                } else {
                    coeffs.push(rng.random_range(-bound..=bound));
                }
            }
            Poly::from_i64s(&coeffs)
        };

        // General sparse/dense random polynomials
        for _ in 0..100 {
            let p = random_poly(&mut rng, 8, 12, 45);
            let s = SturmSeq::new(&p);
            assert_sturm_invariants(&p, &s);
        }

        // Deliberately non-square-free random polynomials
        for _ in 0..50 {
            let a = random_poly(&mut rng, 3, 6, 30);
            let b = random_poly(&mut rng, 3, 6, 30);
            let p = &a.pow(2) * &b;
            let s = SturmSeq::new(&p);
            assert_sturm_invariants(&p, &s);
        }
    }

    fn assert_valid_real_alg(r: &RealAlg) {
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

    fn assert_valid_isolation(poly: &Poly, roots: &[RealAlg]) {
        let sqf = poly.square_free_part();
        let expected_count = SturmSeq::new(poly).total_real_roots();
        assert_eq!(
            roots.len(),
            expected_count,
            "wrong number of isolated real roots for {poly}"
        );

        for r in roots {
            assert_valid_real_alg(r);
            assert!(
                sqf.div_exact(r.poly()).is_some(),
                "root defining poly {} must divide square-free part {sqf} of {poly}",
                r.poly()
            );
        }

        // Must be strictly ascending and non-duplicate
        for w in roots.windows(2) {
            assert!(
                w[0] < w[1],
                "isolated roots must be strictly ascending: {:?} vs {:?}",
                w[0],
                w[1]
            );
            assert_ne!(w[0], w[1]);
        }
    }

    #[test]
    fn sturm_root_counts_and_sign_preservation() {
        // Zero and constant polynomials
        let z = SturmSeq::new(&Poly::zero());
        assert_eq!(z.total_real_roots(), 0);
        assert_eq!(
            z.count_roots_half_open(&Dyadic::from_int(-1), &Dyadic::one()),
            0
        );

        for c in [1i64, -5] {
            let s = SturmSeq::new(&Poly::constant(c));
            assert_eq!(s.total_real_roots(), 0);
            assert_eq!(
                s.count_roots_half_open(&Dyadic::from_int(-10), &Dyadic::from_int(10)),
                0
            );
        }

        // x^2 - 1: roots at -1 and 1
        let quad = Poly::from_i64s(&[-1, 0, 1]);
        let sq = SturmSeq::new(&quad);
        assert_eq!(sq.sign_variations_at_neg_inf(), 2);
        assert_eq!(sq.sign_variations_at_pos_inf(), 0);
        assert_eq!(sq.total_real_roots(), 2);
        assert_eq!(
            sq.count_roots_half_open(&Dyadic::from_int(-2), &Dyadic::from_int(-1)),
            1
        );
        assert_eq!(
            sq.count_roots_half_open(&Dyadic::from_int(-1), &Dyadic::zero()),
            0
        );
        assert_eq!(
            sq.count_roots_half_open(&Dyadic::from_int(-1), &Dyadic::one()),
            1
        );
        assert_eq!(sq.count_roots_half_open(&Dyadic::zero(), &Dyadic::one()), 1);
        assert_eq!(
            sq.count_roots_half_open(&Dyadic::one(), &Dyadic::from_int(2)),
            0
        );
        assert_eq!(
            sq.count_roots_half_open(&Dyadic::from_int(-2), &Dyadic::from_int(2)),
            2
        );

        // Sign preservation across non-normal even-delta step with negative lc: x^4 + x - 1
        // Roots at approx -1.2207 and +0.7245
        let non_normal = Poly::from_i64s(&[-1, 1, 0, 0, 1]);
        for p in [
            non_normal.clone(),
            -&non_normal,
            non_normal.scalar_mul(&Int::from(-6)),
        ] {
            let s = SturmSeq::new(&p);
            assert_eq!(s.total_real_roots(), 2);
            assert_eq!(
                s.count_roots_half_open(&Dyadic::from_int(-2), &Dyadic::from_int(-1)),
                1
            );
            assert_eq!(
                s.count_roots_half_open(&Dyadic::from_int(-1), &Dyadic::zero()),
                0
            );
            assert_eq!(s.count_roots_half_open(&Dyadic::zero(), &Dyadic::one()), 1);
        }

        // Non-square-free with multiple roots on endpoints: x^2 (x - 1) and -(2x - 3)^3 (x + 1)^2
        let mult = Poly::from_i64s(&[0, 0, -1, 1]);
        let sm = SturmSeq::new(&mult);
        assert_eq!(sm.total_real_roots(), 2);
        assert_eq!(
            sm.count_roots_half_open(&Dyadic::from_int(-1), &Dyadic::zero()),
            1
        );
        assert_eq!(
            sm.count_roots_half_open(&Dyadic::zero(), &Dyadic::new(1, -1)),
            0
        );
        assert_eq!(sm.count_roots_half_open(&Dyadic::zero(), &Dyadic::one()), 1);
        assert_eq!(
            sm.count_roots_half_open(&Dyadic::one(), &Dyadic::from_int(2)),
            0
        );

        let mult2 = -(&Poly::from_i64s(&[-3, 2]).pow(3) * &Poly::from_i64s(&[1, 1]).pow(2));
        let sm2 = SturmSeq::new(&mult2);
        assert_eq!(sm2.total_real_roots(), 2);
        assert_eq!(
            sm2.count_roots_half_open(&Dyadic::from_int(-2), &Dyadic::from_int(-1)),
            1
        );
        assert_eq!(
            sm2.count_roots_half_open(&Dyadic::from_int(-1), &Dyadic::new(3, -1)),
            1
        );
        assert_eq!(
            sm2.count_roots_half_open(&Dyadic::new(3, -1), &Dyadic::from_int(2)),
            0
        );

        // No real roots: (x^2 + 1)(x^2 + 4)
        let no_real = &Poly::from_i64s(&[1, 0, 1]) * &Poly::from_i64s(&[4, 0, 1]);
        let sn = SturmSeq::new(&no_real);
        assert_eq!(sn.total_real_roots(), 0);
        assert_eq!(
            sn.count_roots_half_open(&Dyadic::from_int(-100), &Dyadic::from_int(100)),
            0
        );
    }

    #[test]
    fn isolate_exact_dyadic_and_irrational_roots() {
        // Constants and polynomials with no real roots
        assert!(isolate_real_roots(&Poly::one()).is_empty());
        assert!(isolate_real_roots(&Poly::constant(-7)).is_empty());
        assert!(isolate_real_roots(&Poly::from_i64s(&[1, 0, 1])).is_empty());
        assert!(isolate_real_roots(&Poly::from_i64s(&[5, 0, 2, 0, 1])).is_empty());

        // Single root at 0
        let r0 = isolate_real_roots(&Poly::x());
        assert_valid_isolation(&Poly::x(), &r0);
        assert_eq!(r0[0], RealAlg::from_int(0));
        assert_eq!(r0[0].sign(), 0);

        // Exact dyadic roots: -2, -3/4, 1/2, 1
        let dyadic_poly = &Poly::from_i64s(&[-1, 1])
            * &Poly::from_i64s(&[2, 1])
            * &Poly::from_i64s(&[-1, 2])
            * &Poly::from_i64s(&[3, 4]);
        let dyadic_roots = isolate_real_roots(&dyadic_poly);
        assert_valid_isolation(&dyadic_poly, &dyadic_roots);
        let expected_dyadics = [
            Dyadic::from_int(-2),
            Dyadic::new(-3, -2),
            Dyadic::new(1, -1),
            Dyadic::one(),
        ];
        for (root, expected) in dyadic_roots.iter().zip(&expected_dyadics) {
            assert_eq!(root, &RealAlg::from_dyadic(expected.clone()));
            assert!(root.interval().contains(expected));
        }

        // Symmetric integer roots: (x^2 - 1)(x^2 - 4) -> -2, -1, 1, 2
        let sym = &Poly::from_i64s(&[-1, 0, 1]) * &Poly::from_i64s(&[-4, 0, 1]);
        let sym_roots = isolate_real_roots(&sym);
        assert_valid_isolation(&sym, &sym_roots);
        for (root, k) in sym_roots.iter().zip([-2i64, -1, 1, 2]) {
            assert_eq!(root, &RealAlg::from_int(k));
        }

        // Exact non-dyadic rational roots: (3x - 1)(5x + 2) -> -2/5, 1/3
        let rat = &Poly::from_i64s(&[-1, 3]) * &Poly::from_i64s(&[2, 5]);
        let rat_roots = isolate_real_roots(&rat);
        assert_valid_isolation(&rat, &rat_roots);
        assert_eq!(rat_roots[0].sign(), -1);
        assert_eq!(rat_roots[1].sign(), 1);
        // Refine and bracket -2/5 and 1/3 tightly
        rat_roots[0].refine_to_exp(-20);
        rat_roots[1].refine_to_exp(-20);
        assert!(&rat_roots[0].interval().lo * &Dyadic::from_int(5) < Dyadic::from_int(-2));
        assert!(&rat_roots[0].interval().hi * &Dyadic::from_int(5) > Dyadic::from_int(-2));
        assert!(&rat_roots[1].interval().lo * &Dyadic::from_int(3) < Dyadic::one());
        assert!(&rat_roots[1].interval().hi * &Dyadic::from_int(3) > Dyadic::one());

        // Irrational roots: x^2 - 2 -> -sqrt(2), +sqrt(2)
        let sq2 = Poly::from_i64s(&[-2, 0, 1]);
        let sq2_roots = isolate_real_roots(&sq2);
        assert_valid_isolation(&sq2, &sq2_roots);
        assert_eq!(sq2_roots[0].sign(), -1);
        assert_eq!(sq2_roots[1].sign(), 1);
        sq2_roots[1].refine_to_exp(-24);
        let iv = sq2_roots[1].interval();
        assert!(iv.width() <= Dyadic::pow2(-24));
        assert!(&iv.lo * &iv.lo < Dyadic::from_int(2));
        assert!(&iv.hi * &iv.hi > Dyadic::from_int(2));
        drop(iv);

        // Irrational cubic root: x^3 - 2 -> cbrt(2)
        let cb2 = Poly::from_i64s(&[-2, 0, 0, 1]);
        let cb2_roots = isolate_real_roots(&cb2);
        assert_valid_isolation(&cb2, &cb2_roots);
        assert_eq!(cb2_roots[0].sign(), 1);
        cb2_roots[0].refine_to_exp(-16);
        let iv = cb2_roots[0].interval();
        assert!(&iv.lo * &iv.lo * &iv.lo < Dyadic::from_int(2));
        assert!(&iv.hi * &iv.hi * &iv.hi > Dyadic::from_int(2));
        drop(iv);

        // Mixed exact dyadic, irrational, repeated, complex, and negative non-unit content:
        // -6 * x^2 * (2x - 1)^3 * (x^2 - 2)^2 * (x^2 + 1)
        // Distinct real roots in order: -sqrt(2), 0, 1/2, +sqrt(2)
        let mixed = (&Poly::x().pow(2)
            * &Poly::from_i64s(&[-1, 2]).pow(3)
            * &Poly::from_i64s(&[-2, 0, 1]).pow(2)
            * &Poly::from_i64s(&[1, 0, 1]))
            .scalar_mul(&Int::from(-6));
        let mixed_roots = isolate_real_roots(&mixed);
        assert_valid_isolation(&mixed, &mixed_roots);
        assert_eq!(mixed_roots[0], sq2_roots[0]);
        assert_eq!(mixed_roots[1], RealAlg::from_int(0));
        assert_eq!(mixed_roots[2], RealAlg::from_dyadic(Dyadic::new(1, -1)));
        assert_eq!(mixed_roots[3], sq2_roots[1]);
        assert_eq!(
            mixed_roots.iter().map(RealAlg::sign).collect::<Vec<_>>(),
            vec![-1, 0, 1, 1]
        );
    }

    #[test]
    fn isolate_wilkinson_and_mignotte_real_roots() {
        // Wilkinson W_n(x) = prod_{k=1..n} (x - k)
        for n in [6i64, 12] {
            let w = wilkinson(n);
            let roots = isolate_real_roots(&w);
            assert_valid_isolation(&w, &roots);
            for (i, root) in roots.iter().enumerate() {
                let k = (i as i64) + 1;
                assert_eq!(root, &RealAlg::from_int(k));
                assert!(root.interval().contains(&Dyadic::from_int(k)));
                assert_eq!(root.sign(), 1);
            }
        }

        // Mignotte M(x) = x^n - (a*x - 1)^2 with even n has 4 real roots,
        // two of which are tightly clustered on either side of 1/a.
        for (n, a) in [(6usize, 50i64), (10, 100)] {
            let m = mignotte(n, a);
            let roots = isolate_real_roots(&m);
            assert_valid_isolation(&m, &roots);
            assert_eq!(roots.len(), 4);
            assert_eq!(
                roots.iter().map(RealAlg::sign).collect::<Vec<_>>(),
                vec![-1, 1, 1, 1]
            );

            // The two clustered roots straddle 1/a: roots[1] < 1/a < roots[2]
            let one_over_a = isolate_real_roots(&Poly::from_i64s(&[-1, a]))
                .pop()
                .unwrap();
            assert!(roots[0] < roots[1]);
            assert!(roots[1] < one_over_a);
            assert!(one_over_a < roots[2]);
            assert!(roots[2] < roots[3]);
        }
    }

    #[test]
    fn exact_equality_and_ordering_across_different_defining_polys() {
        // sqrt(2) from several different defining polynomials
        let sq2_base = isolate_real_roots(&Poly::from_i64s(&[-2, 0, 1])); // [-sqrt(2), sqrt(2)]
        let neg_sq2 = &sq2_base[0];
        let pos_sq2 = &sq2_base[1];

        let sq2_times_sq3 =
            isolate_real_roots(&(&Poly::from_i64s(&[-2, 0, 1]) * &Poly::from_i64s(&[-3, 0, 1]))); // [-sqrt(3), -sqrt(2), sqrt(2), sqrt(3)]
        assert_eq!(sq2_times_sq3.len(), 4);
        assert_eq!(&sq2_times_sq3[1], neg_sq2);
        assert_eq!(&sq2_times_sq3[2], pos_sq2);
        assert_ne!(&sq2_times_sq3[0], neg_sq2);
        assert_ne!(&sq2_times_sq3[3], pos_sq2);

        // (x^2 - 2)(2x - 3): 3/2 = 1.5 is close to sqrt(2) ~ 1.4142
        let sq2_and_three_halves =
            isolate_real_roots(&(&Poly::from_i64s(&[-2, 0, 1]) * &Poly::from_i64s(&[-3, 2])));
        assert_eq!(sq2_and_three_halves.len(), 3);
        assert_eq!(&sq2_and_three_halves[0], neg_sq2);
        assert_eq!(&sq2_and_three_halves[1], pos_sq2);
        assert_eq!(
            sq2_and_three_halves[2],
            RealAlg::from_dyadic(Dyadic::new(3, -1))
        );
        assert!(pos_sq2 < &sq2_and_three_halves[2]);
        assert!(&sq2_and_three_halves[2] < &sq2_times_sq3[3]); // sqrt(2) < 3/2 < sqrt(3)

        // x^4 - 4 = (x^2 - 2)(x^2 + 2)
        let x4_minus_4 = isolate_real_roots(&Poly::from_i64s(&[-4, 0, 0, 0, 1]));
        assert_eq!(x4_minus_4.len(), 2);
        assert_eq!(&x4_minus_4[0], neg_sq2);
        assert_eq!(&x4_minus_4[1], pos_sq2);

        // Exact integer and dyadic equality across constructors and isolated roots
        let x3_minus_x = isolate_real_roots(&Poly::from_i64s(&[0, -1, 0, 1])); // -1, 0, 1
        assert_eq!(x3_minus_x.len(), 3);
        assert_eq!(x3_minus_x[0], RealAlg::from_int(-1));
        assert_eq!(x3_minus_x[0], RealAlg::from_dyadic(Dyadic::from_int(-1)));
        assert_eq!(x3_minus_x[1], RealAlg::from_int(0));
        assert_eq!(x3_minus_x[1], RealAlg::from_dyadic(Dyadic::zero()));
        assert_eq!(x3_minus_x[2], RealAlg::from_int(1));
        assert_eq!(x3_minus_x[2], RealAlg::from_dyadic(Dyadic::one()));

        // Exact dyadic with negative and positive exponents: -5/8, 3/4, 8
        for (poly, dy) in [
            (Poly::from_i64s(&[5, 8]), Dyadic::new(-5, -3)),
            (Poly::from_i64s(&[-3, 4]), Dyadic::new(3, -2)),
            (Poly::from_i64s(&[-8, 1]), Dyadic::pow2(3)),
        ] {
            let isolated = isolate_real_roots(&poly).pop().unwrap();
            let direct = RealAlg::from_dyadic(dy);
            assert_eq!(isolated, direct);
            assert_eq!(isolated.cmp(&direct), Ordering::Equal);
            assert_eq!(direct.cmp(&isolated), Ordering::Equal);
        }

        // Non-dyadic rational 1/3 across different polynomials
        let third_a = isolate_real_roots(&Poly::from_i64s(&[-1, 3]))
            .pop()
            .unwrap();
        let third_b =
            isolate_real_roots(&(&Poly::from_i64s(&[-1, 3]) * &Poly::from_i64s(&[-1, 2])))
                .remove(0);
        assert_eq!(third_a, third_b);
        assert_eq!(third_a.cmp(&third_b), Ordering::Equal);

        // Tight rational brackets around sqrt(2): 707/500 < sqrt(2) < 283/200
        let lo_rat = isolate_real_roots(&Poly::from_i64s(&[-707, 500]))
            .pop()
            .unwrap();
        let hi_rat = isolate_real_roots(&Poly::from_i64s(&[-283, 200]))
            .pop()
            .unwrap();
        assert!(lo_rat < *pos_sq2);
        assert!(*pos_sq2 < hi_rat);
        assert!(lo_rat < hi_rat);
        assert_ne!(lo_rat, *pos_sq2);
        assert_ne!(*pos_sq2, hi_rat);

        // Shared interval endpoint: exact 1 vs open interval (1, 2) for sqrt(2), and (0, 1) for 1/3
        let exact_one = RealAlg::from_int(1);
        let sq2_open = RealAlg::from_parts(
            Poly::from_i64s(&[-2, 0, 1]),
            Interval::open(Dyadic::one(), Dyadic::from_int(2)),
        );
        let third_open = RealAlg::from_parts(
            Poly::from_i64s(&[-1, 3]),
            Interval::open(Dyadic::zero(), Dyadic::one()),
        );
        assert!(third_open < exact_one);
        assert!(exact_one < sq2_open);
        assert!(third_open < sq2_open);
        assert_ne!(exact_one, sq2_open);
        assert_ne!(exact_one, third_open);

        // Total order check across a mixed sorted collection (reflexivity, antisymmetry, transitivity)
        let mut sorted = vec![
            sq2_times_sq3[0].clone(),                  // -sqrt(3)
            neg_sq2.clone(),                           // -sqrt(2)
            RealAlg::from_int(-1),                     // -1
            RealAlg::from_dyadic(Dyadic::new(-5, -3)), // -5/8
            RealAlg::from_int(0),                      // 0
            third_a,                                   // 1/3
            RealAlg::from_dyadic(Dyadic::new(3, -2)),  // 3/4
            RealAlg::from_int(1),                      // 1
            lo_rat,                                    // 1.414
            pos_sq2.clone(),                           // sqrt(2)
            hi_rat,                                    // 1.415
            RealAlg::from_dyadic(Dyadic::new(3, -1)),  // 3/2
            sq2_times_sq3[3].clone(),                  // sqrt(3)
            RealAlg::from_dyadic(Dyadic::pow2(3)),     // 8
        ];
        let expected = sorted.clone();
        sorted.reverse();
        sorted.sort();
        assert_eq!(sorted, expected);

        for i in 0..expected.len() {
            for j in 0..expected.len() {
                assert_eq!(
                    expected[i].cmp(&expected[j]),
                    i.cmp(&j),
                    "order mismatch at ({i}, {j})"
                );
                assert_eq!(expected[i] == expected[j], i == j);
            }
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
    #[should_panic]
    fn isolate_real_roots_zero_poly_panics() {
        let _ = isolate_real_roots(&Poly::zero());
    }
}
