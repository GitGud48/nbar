use std::cmp::Ordering;
use std::collections::VecDeque;
use rug::Complete;
use std::cell::{Ref,RefCell};

use crate::dyadic::Dyadic;
use crate::int::{self, Int};
use crate::poly::Poly;
use std::cmp::{min,max};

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
        &self.lo >= &other.hi || &self.hi <= &other.lo
    }
}

/// A real algebraic number represented by a square-free primitive defining polynomial (positive leading coeff) and a dyadic isolating interval.
#[derive(Clone, Debug)]
pub struct RealAlg {
    poly: Poly,
    interval: RefCell<Interval>, // This is so we can always make a mutable reference so that when we do ordering and we refine we don't lose our refinements
}

impl RealAlg {
    /// Constructs a `RealAlg` from a square-free primitive polynomial and a verified isolating interval.
    pub(crate) fn from_parts(poly: Poly, interval: Interval) -> Self {
        debug_assert!(!poly.is_zero() && poly.degree().unwrap_or(0) >= 1);
        debug_assert!(interval.lo <= interval.hi);

        if interval.lo == interval.hi {
            debug_assert_eq!(poly.sign_at_dyadic(&interval.lo), 0);
        } else {
            let s_lo = poly.sign_at_dyadic(&interval.lo);
            let s_hi = poly.sign_at_dyadic(&interval.hi);
            debug_assert!(s_lo != 0 && s_hi != 0 && s_lo != s_hi);
        }
        Self { poly, interval: RefCell::new(interval)}
    }

    pub fn from_dyadic(x: Dyadic) -> Self {
        if x.is_zero() {
            return Self { poly: Poly::zero(), interval: RefCell::new(Interval::exact(Dyadic::zero())) };
        }
        let mut coeffs = Vec::new();
        coeffs.push((-x.mantissa()).complete());
        coeffs.push(int::one()<<x.exp());
        let p = Poly::from_coeffs(coeffs);
        let d = Poly::cauchy_root_bound(&p).unwrap();
        Self { poly:p, interval: RefCell::new(Interval::exact(d)) }
    }

    pub fn from_int(n: impl Into<crate::int::Int>) -> Self {
        let x = n.into();
        if x.is_zero() {
            return Self { poly: Poly::zero(), interval: RefCell::new(Interval::exact(Dyadic::zero())) };
        }
        let mut coeffs = Vec::new();
        coeffs.push(-x.clone());
        coeffs.push(int::one());
        let p = Poly::from_coeffs(coeffs);
        let d = Dyadic::from_int(x);
        Self { poly:p, interval: RefCell::new(Interval::exact(d)) }
    }

    pub fn poly(&self) -> &Poly {
        &self.poly
    }

    pub fn interval(&self) -> Ref<'_,Interval> {
        self.interval.borrow()
    }

    /// Halves the isolating interval once. Collapses to an exact interval if the midpoint is the root.
    pub fn refine(&self) {
        if self.interval().lo == self.interval().hi {
            return
        }
        let m = self.interval().midpoint();
        let s1 = self.poly.sign_at_dyadic(&self.interval().lo);
        let s2 = self.poly.sign_at_dyadic(&m);
        if s2 == 0 {
            self.interval.borrow_mut().lo = m.clone();
            self.interval.borrow_mut().hi = m; // GODAMNNNN I WISH I COULD WRITE l=r=m
            return
        }
        if s1 != s2 {
            self.interval.borrow_mut().hi = m;
            return
        }
        self.interval.borrow_mut().lo = m;
        return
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
            return 1
        } else if self.interval().hi < Dyadic::zero() {
            return -1
        }
        let s1 = self.poly.sign_at_dyadic(&self.interval().lo);
        let s2 = self.poly.sign_at_dyadic(&Dyadic::zero());
        if s2 == 0 {
            return 0
        } else if s1 != s2 {
            return -1
        }
        1
    }
}

/// Isolates all distinct real roots of `poly` in strictly ascending order.
///
/// Handles square-free reduction, Cauchy bound `[-B, B]`, exact dyadic midpoint hits,
/// and recursive Sturm bisection.
pub fn isolate_real_roots(poly: &Poly) -> Vec<RealAlg> {
    assert!(!poly.is_zero(), "All real roots of the zero polynomial is unfortunately not representable in a vector");
    let p = poly.square_free_part();
    let b = -p.cauchy_root_bound().unwrap();
    let s = SturmSeq::new(&p);
    let mut intervals = VecDeque::new();
    let mut out = Vec::new();
    intervals.push_back(Interval::open(b.clone(),-b));
    while let Some(i) = intervals.pop_front() {
        let c = s.count_roots_half_open(&i.lo, &i.hi);
        match c {
            0 => continue,
            1 => { out.push(RealAlg::from_parts(p.clone(), i));
            continue; }
            _ => {}
        }
        let m = i.midpoint();
        match p.sign_at_dyadic(&m) {
            0 => out.push(RealAlg::from_parts(p.clone(), Interval::exact(m.clone()))),
            _ => {}
        }
        intervals.push_back(Interval::open(i.lo,m.clone()));
        intervals.push_back(Interval::open(m, i.hi));
    }
    out
}

impl PartialEq for RealAlg {
    fn eq(&self, other: &Self) -> bool {
        let g = Poly::gcd(&self.poly,&other.poly);
        if self.interval().hi > other.interval().lo && other.interval().hi > self.interval().lo {

            return g.sign_at_dyadic(min(&self.interval().hi,&other.interval().hi)) != g.sign_at_dyadic(max(&self.interval().lo,&other.interval().lo))
        }
        false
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
        if self == other {
            return Ordering::Equal;
        }
        while self.interval().hi > other.interval().lo && other.interval().hi > self.interval().lo {
            self.refine();
            other.refine();
        }
        if self.interval().hi <= other.interval().lo {
            return Ordering::Less;
        }
        Ordering::Greater
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::rngs::StdRng;
    use rand::{RngExt, SeedableRng};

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
            let delta = a.degree().unwrap() - b.degree().unwrap();
            let r = a.pseudo_rem(b);
            if r.is_zero() {
                break;
            }
            let mut next = r.div_content();
            if !(b.leading_sign() < 0 && delta % 2 == 0) {
                next.neg_in_place();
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

    fn sign_variations(signs: impl IntoIterator<Item = i8>) -> usize {
        let mut prev = 0i8;
        let mut count = 0usize;
        for s in signs {
            if s == 0 {
                continue;
            }
            if prev != 0 && s != prev {
                count += 1;
            }
            prev = s;
        }
        count
    }

    fn variations_neg_inf(terms: &[Poly]) -> usize {
        sign_variations(terms.iter().map(|p| {
            let s = p.leading_sign();
            if p.degree().unwrap() % 2 == 1 { -s } else { s }
        }))
    }

    fn variations_pos_inf(terms: &[Poly]) -> usize {
        sign_variations(terms.iter().map(Poly::leading_sign))
    }

    fn variations_at(terms: &[Poly], x: &Dyadic) -> usize {
        sign_variations(terms.iter().map(|p| p.sign_at_dyadic(x)))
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
            let delta = a.degree().unwrap() - b.degree().unwrap();
            let mut expected = a.pseudo_rem(b).div_content();
            if !(b.leading_sign() < 0 && delta % 2 == 0) {
                expected.neg_in_place();
            }
            assert_eq!(c, &expected, "Sturm sign relation failed for ({a}, {b}, {c})");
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
            assert_eq!(variations_neg_inf(s.terms()) - variations_pos_inf(s.terms()), 0);
        }

        for p in [
            Poly::from_i64s(&[-4, 6]),  // 6x - 4
            Poly::from_i64s(&[4, -6]),  // -6x + 4
        ] {
            let s = SturmSeq::new(&p);
            assert_sturm_invariants(&p, &s);
            assert_eq!(variations_neg_inf(s.terms()) - variations_pos_inf(s.terms()), 1);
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
        assert_eq!(variations_neg_inf(s.terms()) - variations_pos_inf(s.terms()), 2);

        // Negated polynomial preserves all root counts
        let neg_p = -&p;
        let neg_s = SturmSeq::new(&neg_p);
        assert_sturm_invariants(&neg_p, &neg_s);
        assert_eq!(
            variations_neg_inf(neg_s.terms()) - variations_pos_inf(neg_s.terms()),
            2
        );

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
                    variations_neg_inf(seq.terms()) - variations_pos_inf(seq.terms()),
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
        let t = s.terms();
        assert_eq!(variations_neg_inf(t) - variations_pos_inf(t), 2);
        // Half-open (lo, hi] counts must work even when lo or hi is a multiple root!
        assert_eq!(variations_at(t, &Dyadic::from_int(-1)) - variations_at(t, &Dyadic::zero()), 1);
        assert_eq!(variations_at(t, &Dyadic::zero()) - variations_at(t, &Dyadic::new(1, -1)), 0);
        assert_eq!(variations_at(t, &Dyadic::zero()) - variations_at(t, &Dyadic::one()), 1);
        assert_eq!(variations_at(t, &Dyadic::one()) - variations_at(t, &Dyadic::from_int(2)), 0);

        // Pure repeated real and complex factors with negative signs and non-unit contents
        let cases = [
            (Poly::from_i64s(&[-1, 1]).pow(2), 1),
            (-Poly::from_i64s(&[-1, 1]).pow(2), 1),
            (Poly::from_i64s(&[-3, 2]).pow(4).scalar_mul(&Int::from(-6)), 1),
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
                variations_neg_inf(seq.terms()) - variations_pos_inf(seq.terms()),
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
            assert_eq!(
                variations_neg_inf(s.terms()) - variations_pos_inf(s.terms()),
                n as usize
            );
        }

        // Even-degree Mignotte polynomials have 4 distinct real roots
        // (two very close near 1/a, one negative near -a^(2/(n-2)), one positive)
        for n in [10usize, 14, 20] {
            let m = mignotte(n, 100);
            let s = SturmSeq::new(&m);
            assert_sturm_invariants(&m, &s);
            assert_eq!(variations_neg_inf(s.terms()) - variations_pos_inf(s.terms()), 4);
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

    #[test]
    fn sturm_root_counts_and_sign_preservation() {
        todo!()
    }

    #[test]
    fn isolate_exact_dyadic_and_irrational_roots() {
        todo!()
    }

    #[test]
    fn isolate_wilkinson_and_mignotte_real_roots() {
        todo!()
    }

    #[test]
    fn exact_equality_and_ordering_across_different_defining_polys() {
        todo!()
    }
}