use super::Poly;

impl Poly {
    //Yun's square-free decomposition
    pub fn square_free_decomposition(&self) -> Vec<(Self, usize)> {
        if self.is_zero() {
            return Vec::new();
        }

        let f = self.primitive_part();
        let df = f.derivative();

        let mut a = Vec::new();
        a.push((Self::gcd(&f, &df), 0));
        let mut b = Self::div_exact(&f, &a[0].0).unwrap();
        let mut c = Self::div_exact(&df, &a[0].0).unwrap();
        let mut i = 1;
        while !b.is_one() {
            let d = &c - b.derivative();
            a.push((Self::gcd(&b, &d), i));
            b = Self::div_exact(&b, &a[i].0).unwrap();
            c = Self::div_exact(&d, &a[i].0).unwrap();
            i += 1;
        }
        a.retain(|x| x.1 != 0 && !x.0.is_one());
        a
    }

    pub fn square_free_part(&self) -> Self {
        if self.is_zero() {
            return Self::zero();
        }

        let f = self.primitive_part();
        let df = f.derivative();
        Self::div_exact(&f, &Self::gcd(&f, &df)).unwrap()
    }

    pub fn is_square_free(&self) -> bool {
        Self::gcd(self,&self.derivative()).degree() == Some(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::int::Int;
    use rand::rngs::StdRng;
    use rand::{RngExt, SeedableRng};

    fn verify_sqfree_decomposition(p: &Poly, decomp: &[(Poly, usize)]) {
        if p.is_zero() || p.degree() == Some(0) {
            assert!(
                decomp.is_empty(),
                "expected empty decomposition for zero/constant {p}, got {decomp:?}"
            );
            return;
        }

        assert!(
            !decomp.is_empty(),
            "non-constant polynomial {p} must have non-empty decomposition"
        );

        let mut prev_mult = 0;
        let mut reconstructed = Poly::one();
        let mut sqfree_prod = Poly::one();

        for (i, (factor, mult)) in decomp.iter().enumerate() {
            assert!(
                *mult > prev_mult,
                "multiplicities must be strictly increasing and >= 1, got {decomp:?}"
            );
            prev_mult = *mult;

            assert!(
                factor.degree().is_some_and(|d| d >= 1),
                "each decomposition factor must be non-constant, got {factor}"
            );
            assert_eq!(factor.content(), 1, "factor {factor} must be primitive");
            assert_eq!(
                factor.leading_sign(),
                1,
                "factor {factor} must have positive leading coeff"
            );
            assert_eq!(
                Poly::gcd(factor, &factor.derivative()).degree(),
                Some(0),
                "factor {factor} must itself be square-free"
            );

            for (other, _) in &decomp[i + 1..] {
                assert_eq!(
                    Poly::gcd(factor, other),
                    Poly::one(),
                    "factors {factor} and {other} must be pairwise coprime"
                );
            }

            reconstructed = &reconstructed * &factor.pow(*mult as u32);
            sqfree_prod = &sqfree_prod * factor;
        }

        assert_eq!(
            reconstructed,
            p.primitive_part(),
            "product of factor^mult must equal primitive part of {p}"
        );
        assert_eq!(
            sqfree_prod,
            p.square_free_part(),
            "product of decomposition factors must equal square_free_part of {p}"
        );
    }

    fn random_nonconstant_poly(rng: &mut StdRng, max_deg: usize, bound: i64) -> Poly {
        let deg = rng.random_range(1..=max_deg);
        let mut coeffs = Vec::with_capacity(deg + 1);
        for _ in 0..deg {
            coeffs.push(rng.random_range(-bound..=bound));
        }
        let mut lc = 0;
        while lc == 0 {
            lc = rng.random_range(-bound..=bound);
        }
        coeffs.push(lc);
        Poly::from_i64s(&coeffs)
    }

    #[test]
    fn square_free_decomposition_zero_and_constants() {
        for p in [
            Poly::zero(),
            Poly::one(),
            Poly::constant(-1),
            Poly::constant(7),
            Poly::constant(-42),
        ] {
            let decomp = p.square_free_decomposition();
            verify_sqfree_decomposition(&p, &decomp);
        }
    }

    #[test]
    fn square_free_decomposition_exact_cases() {
        // Linear and square-free cases with sign/content normalization
        let p_lin = Poly::from_i64s(&[-4, -6]); // -6x - 4 = -2(3x + 2)
        assert_eq!(
            p_lin.square_free_decomposition(),
            vec![(Poly::from_i64s(&[2, 3]), 1)]
        );

        // Pure powers (including monomial and non-monic negative non-primitive)
        let x5 = Poly::x().pow(5);
        assert_eq!(x5.square_free_decomposition(), vec![(Poly::x(), 5)]);

        let non_monic_pow = Poly::from_i64s(&[-3, 2]).pow(4).scalar_mul(&Int::from(-10));
        assert_eq!(
            non_monic_pow.square_free_decomposition(),
            vec![(Poly::from_i64s(&[-3, 2]), 4)]
        );

        let neg_quad_cube = Poly::from_i64s(&[12, 0, -6]).pow(3); // (-6(x^2 - 2))^3
        assert_eq!(
            neg_quad_cube.square_free_decomposition(),
            vec![(Poly::from_i64s(&[-2, 0, 1]), 3)]
        );

        // Already square-free reducible polynomial stays grouped at multiplicity 1
        let sqf = &Poly::from_i64s(&[-1, 1]) * &Poly::from_i64s(&[1, 1]) * &Poly::from_i64s(&[2, 1]);
        assert_eq!(sqf.square_free_decomposition(), vec![(sqf.clone(), 1)]);

        // Consecutive multiplicities 1, 2, 3 with non-monic factors and negative content
        let f1 = Poly::from_i64s(&[-1, 2]); // 2x - 1
        let f2 = Poly::from_i64s(&[1, 0, 3]); // 3x^2 + 1
        let f3 = Poly::from_i64s(&[2, 5]); // 5x + 2
        let mixed = (&f1 * &f2.pow(2) * &f3.pow(3)).scalar_mul(&Int::from(-12));
        let decomp = mixed.square_free_decomposition();
        assert_eq!(decomp, vec![(f1.clone(), 1), (f2.clone(), 2), (f3.clone(), 3)]);
        verify_sqfree_decomposition(&mixed, &decomp);

        // Gaps in multiplicities (missing 1, 3, 4)
        let gapped = &f2.pow(2) * &f3.pow(5);
        let decomp_gapped = gapped.square_free_decomposition();
        assert_eq!(decomp_gapped, vec![(f2.clone(), 2), (f3.clone(), 5)]);
        verify_sqfree_decomposition(&gapped, &decomp_gapped);

        // Multiple distinct irreducible factors sharing the same multiplicity get grouped
        let a = Poly::from_i64s(&[-1, 1]); // x - 1
        let b = Poly::from_i64s(&[2, 1]); // x + 2
        let c = Poly::from_i64s(&[1, 2]); // 2x + 1
        let d = Poly::from_i64s(&[1, 0, 1]); // x^2 + 1
        let grouped = &a.pow(2) * &b.pow(2) * &c.pow(3) * &d.pow(3);
        let decomp_grouped = grouped.square_free_decomposition();
        assert_eq!(decomp_grouped, vec![(&a * &b, 2), (&c * &d, 3)]);
        verify_sqfree_decomposition(&grouped, &decomp_grouped);

        // High multiplicities
        let high = &Poly::x().pow(10) * &f1.pow(6) * &Poly::from_i64s(&[1, 1, 1]).pow(2);
        let decomp_high = high.square_free_decomposition();
        assert_eq!(
            decomp_high,
            vec![
                (Poly::from_i64s(&[1, 1, 1]), 2),
                (f1, 6),
                (Poly::x(), 10),
            ]
        );
        verify_sqfree_decomposition(&high, &decomp_high);
    }

    #[test]
    fn square_free_decomposition_large_coefficients() {
        let big = (Int::from(1) << 100u32) + Int::from(13);
        let f1 = Poly::from_coeffs([big.clone(), Int::from(2)]);
        let f2 = Poly::from_coeffs([Int::from(-3), big.clone(), Int::from(1)]);
        let f3 = Poly::from_coeffs([Int::from(5), Int::from(&big + 4)]);

        let p = &f1 * &f2.pow(2) * &f3.pow(3);
        let decomp = p.square_free_decomposition();
        verify_sqfree_decomposition(&p, &decomp);
        assert_eq!(decomp, vec![(f1, 1), (f2, 2), (f3, 3)]);
    }

    #[test]
    fn square_free_part_cases_and_properties() {
        assert_eq!(Poly::zero().square_free_part(), Poly::zero());

        for c in [1, -1, 5, -12, 100] {
            assert_eq!(Poly::constant(c).square_free_part(), Poly::one());
        }

        let f1 = Poly::from_i64s(&[-1, 1]); // x - 1
        let f2 = Poly::from_i64s(&[3, 2]); // 2x + 3
        let f3 = Poly::from_i64s(&[1, 0, 1]); // x^2 + 1
        let expected_sqf = &f1 * &f2 * &f3;

        // Already square-free (with negative content)
        assert_eq!(
            expected_sqf.scalar_mul(&Int::from(-6)).square_free_part(),
            expected_sqf
        );

        // Pure powers
        for k in 1..=6u32 {
            assert_eq!(f2.pow(k).square_free_part(), f2);
            assert_eq!(
                f2.pow(k).scalar_mul(&Int::from(-9)).square_free_part(),
                f2
            );
        }

        // Mixed multiplicities, idempotence, power invariance, divisibility
        let p = (&f1 * &f2.pow(2) * &f3.pow(4)).scalar_mul(&Int::from(-18));
        let sq = p.square_free_part();
        assert_eq!(sq, expected_sqf);
        assert_eq!(sq.square_free_part(), sq);
        assert!(p.primitive_part().div_exact(&sq).is_some());
        for k in 1..=4u32 {
            assert_eq!(p.pow(k).square_free_part(), sq);
        }

        // Multiplicativity on coprime polynomials
        let left = (&f1.pow(3) * &f2.pow(2)).scalar_mul(&Int::from(-4));
        let right = f3.pow(5).scalar_mul(&Int::from(7));
        assert_eq!(
            (&left * &right).square_free_part(),
            &left.square_free_part() * &right.square_free_part()
        );
    }

    #[test]
    fn square_free_randomized_decompositions() {
        let mut rng = StdRng::seed_from_u64(0x50F_0001);
        for _ in 0..100 {
            let num_factors = rng.random_range(1..=4);
            let mut poly = Poly::constant(loop {
                let c = rng.random_range(-10..=10);
                if c != 0 {
                    break c;
                }
            });
            for _ in 0..num_factors {
                let base = random_nonconstant_poly(&mut rng, 3, 6);
                let mult = rng.random_range(1..=4u32);
                poly = &poly * &base.pow(mult);
            }

            let decomp = poly.square_free_decomposition();
            verify_sqfree_decomposition(&poly, &decomp);

            let sq = poly.square_free_part();
            assert_eq!(sq.square_free_part(), sq);
            assert!(poly.primitive_part().div_exact(&sq).is_some());
        }
    }

    #[test]
    fn is_square_free_zero_and_constants() {
        assert!(!Poly::zero().is_square_free());
        assert!(Poly::one().is_square_free());
        assert!(Poly::constant(-1).is_square_free());
        assert!(Poly::constant(5).is_square_free());
        assert!(Poly::constant(-12).is_square_free());
    }

    #[test]
    fn is_square_free_returns_true_for_square_free_polynomials() {
        let square_free_cases = [
            Poly::x(),
            Poly::from_i64s(&[-1, 1]),         // x - 1
            Poly::from_i64s(&[3, 2]),          // 2x + 3
            Poly::from_i64s(&[4, -6]),         // -6x + 4
            Poly::from_i64s(&[-1, 0, 1]),      // x^2 - 1
            Poly::from_i64s(&[1, 0, 1]),       // x^2 + 1
            &Poly::from_i64s(&[-1, 1]) * &Poly::from_i64s(&[2, 1]) * &Poly::from_i64s(&[-3, 2]),
        ];
        for p in &square_free_cases {
            assert!(p.is_square_free(), "expected {p} to be square-free");
        }
    }

    #[test]
    fn is_square_free_returns_false_for_repeated_factors() {
        let repeated_factor_cases = [
            Poly::x().pow(2),
            Poly::from_i64s(&[-1, 1]).pow(2), // (x - 1)^2 (gcd with derivative has deg 1)
            Poly::from_i64s(&[1, 2]).pow(2),  // (2x + 1)^2 (gcd with derivative has deg 1)
            Poly::from_i64s(&[-1, 1]).pow(3), // (x - 1)^3 (gcd with derivative has deg 2)
            &Poly::from_i64s(&[-1, 1]).pow(2) * &Poly::from_i64s(&[2, 1]),
            Poly::from_i64s(&[1, 0, 1]).pow(2),
            (&Poly::from_i64s(&[-1, 1]).pow(2) * &Poly::from_i64s(&[1, 1]).pow(3))
                .scalar_mul(&Int::from(-12)),
        ];
        for p in &repeated_factor_cases {
            assert!(!p.is_square_free(), "expected {p} NOT to be square-free");
        }
    }

    #[test]
    fn is_square_free_consistent_with_square_free_part() {
        let cases = [
            Poly::from_i64s(&[-1, 1]).pow(2),
            &Poly::from_i64s(&[1, 2]).pow(2) * &Poly::from_i64s(&[1, 0, 1]).pow(3),
            Poly::from_i64s(&[-2, 0, 3]).pow(4).scalar_mul(&Int::from(-6)),
        ];
        for p in &cases {
            let sq = p.square_free_part();
            assert!(
                sq.is_square_free(),
                "square_free_part({p}) = {sq} must be square-free"
            );
        }
    }
}
