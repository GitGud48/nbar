use std::collections::VecDeque;

use crate::poly::{Poly, SturmSeq};
use crate::real_alg::{Interval, RealAlg};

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
    let p = s.terms()[0].clone();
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

#[cfg(test)]
mod tests {
    use std::cmp::Ordering;

    use super::*;
    use crate::dyadic::Dyadic;
    use crate::int::Int;
    use crate::poly::sturm::tests::{mignotte, wilkinson};
    use crate::real_alg::tests::assert_valid_real_alg;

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
    #[should_panic]
    fn isolate_real_roots_zero_poly_panics() {
        let _ = isolate_real_roots(&Poly::zero());
    }
}
