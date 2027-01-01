use verin_summation::difference_field::Tower;
use verin_summation::field::Field;
use verin_summation::infinite::convergence::{Convergence, Test, of_element, of_ratio};
use verin_summation::infinite::rational::partial_fractions;
use verin_summation::infinite::telescoped::{TelescopedSum, telescoped_sum};

use crate::support::{constant, with_functions};

#[test]
fn hypergeometric_terms_are_decided() {
    with_functions(&[], |f, read| {
        for (ratio, expected) in [
            // zⁿ/n!, n! zⁿ, and n³/2ⁿ
            ("3/(n + 1)", Convergence::Absolute(Test::Ratio)),
            ("(n + 1)/100", Convergence::Divergent(Test::Ratio)),
            ("(n + 1)^3/(2*n^3)", Convergence::Absolute(Test::Ratio)),
            // 1/n² and 1/n
            ("n^2/(n + 1)^2", Convergence::Absolute(Test::Gauss)),
            ("n/(n + 1)", Convergence::Divergent(Test::Gauss)),
            // C(2n, n)/4ⁿ ~ n^(-1/2), alone and with a sign
            ("(2*n + 1)/(2*n + 2)", Convergence::Divergent(Test::Gauss)),
            (
                "-(2*n + 1)/(2*n + 2)",
                Convergence::Conditional(Test::Dirichlet),
            ),
            // C(2n, n)²/16ⁿ ~ 1/(π n), just not
            (
                "(2*n + 1)^2/(2*n + 2)^2",
                Convergence::Divergent(Test::Gauss),
            ),
            ("-1", Convergence::Divergent(Test::Terms)),
        ] {
            assert_eq!(of_ratio(f, &read(ratio))?, expected, "{ratio}");
        }
        Ok(())
    });
}

#[test]
fn a_parameter_in_the_exponent_gives_the_condition() {
    with_functions(&["a"], |f, read| {
        // (a)ₙ/n! ~ n^(a-1): converges exactly for Re a < 0.
        assert_eq!(
            of_ratio(f, &read("(n + a)/(n + 1)"))?,
            Convergence::Where {
                negative_real_part: constant(read, "a"),
                test: Test::Gauss,
            }
        );
        Ok(())
    });
}

#[test]
fn harmonic_numbers_are_compared_with_logarithms() {
    with_functions(&[], |f, read| {
        let mut tower = Tower::new(f, 1);
        let h = tower.adjoin_sum(&tower.rational(read("1/n")))?;
        let harmonic = h.add(f, &tower.rational(read("1/n")))?;
        let summand = harmonic.multiply(f, &tower.rational(read("1/(n*(n + 1))")))?;
        assert_eq!(
            of_element(&tower, &summand)?,
            Convergence::Absolute(Test::Comparison)
        );
        assert_eq!(of_element(&tower, &harmonic)?, Convergence::Undecided);
        Ok(())
    });
}

/// `Σ H(n)/(n(n+1)) = ζ(2)`: the telescoper leaves the sum of `1/n²`.
#[test]
#[ignore = "slow: harmonic numbers of two orders"]
fn a_series_of_harmonic_numbers_telescopes() {
    with_functions(&[], |f, read| {
        let mut tower = Tower::new(f, 1);
        let h = tower.adjoin_sum(&tower.rational(read("1/n")))?;
        tower.adjoin_sum(&tower.rational(read("1/n^2")))?;
        // H(n) = h(n) + 1/n
        let harmonic = h.add(f, &tower.rational(read("1/n")))?;
        let summand = harmonic.multiply(f, &tower.rational(read("1/(n*(n + 1))")))?;
        let TelescopedSum { limit, rest, .. } = telescoped_sum(&tower, 2, &summand)?.unwrap();
        assert!(f.is_zero(&rest));
        assert!(f.constants.is_zero(&limit.constant));
        assert_eq!(limit.terms.len(), 1);
        assert_eq!(limit.terms[&vec![0, 1]], constant(read, "1"));
        Ok(())
    });
}

/// Without the sum of `1/n²` in the tower, the reduction finds it.
#[test]
#[ignore = "slow: reductions with harmonic numbers"]
fn a_rational_sum_is_split_off() {
    with_functions(&[], |f, read| {
        let mut tower = Tower::new(f, 1);
        let h = tower.adjoin_sum(&tower.rational(read("1/n")))?;
        let harmonic = h.add(f, &tower.rational(read("1/n")))?;
        let summand = harmonic.multiply(f, &tower.rational(read("1/(n*(n + 1))")))?;
        let TelescopedSum { limit, rest, .. } = telescoped_sum(&tower, 1, &summand)?.unwrap();
        assert!(limit.terms.is_empty());
        // All of ζ(2) is in the rest, up to a telescoping part.
        let parts = partial_fractions(f, &rest)?;
        assert!(parts.iter().any(|part| part.coefficients.len() == 2));
        // Σ H(n)/n² = 2 ζ(3) is no consequence of telescoping.
        let euler = harmonic.multiply(f, &tower.rational(read("1/n^2")))?;
        assert!(telescoped_sum(&tower, 1, &euler)?.is_none());
        Ok(())
    });
}
