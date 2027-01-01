use verin_summation::difference_field::{Element, Tower};
use verin_summation::infinite::convergence::{Convergence, Test};
use verin_summation::infinite::leading_term::decide;
use verin_summation::reading::{Constant, Constants};

use crate::support::with_functions;

/// Decides products of powers: exponents of `H(n-1)`, of `Σ_{j<n} 1/j²`, of
/// `2ⁿ`, and of `(-1)ⁿ`, and a rational factor.
#[allow(clippy::type_complexity)]
fn assert_cases(cases: &[([usize; 2], i32, bool, &str, Convergence<Constant>)]) {
    with_functions(&[], |f, read| {
        let mut tower = Tower::new(f, 1);
        let h = tower.adjoin_sum(&tower.rational(read("1/n")))?;
        let h2 = tower.adjoin_sum(&tower.rational(read("1/n^2")))?;
        let two = tower.adjoin_product(&read("2"))?.unwrap();
        let half = two.inverse(f)?.unwrap();
        for (sums, power, sign, factor, expected) in cases {
            let mut e = tower.rational(read(factor));
            for (base, exponent) in [(&h, sums[0]), (&h2, sums[1])] {
                for _ in 0..exponent {
                    e = e.multiply(f, base)?;
                }
            }
            for _ in 0..power.abs() {
                e = e.multiply(f, if *power > 0 { &two } else { &half })?;
            }
            if *sign {
                e = e.multiply(f, &tower.sign())?;
            }
            assert_eq!(decide(&tower, &e)?, *expected, "{sums:?} {power} {factor}");
        }
        Ok(())
    });
}

#[test]
fn sums_with_harmonic_numbers_are_decided() {
    use Convergence::{Absolute, Divergent};
    assert_cases(&[
        ([1, 0], 0, false, "1", Divergent(Test::Comparison)),
        ([1, 0], 0, false, "1/n", Divergent(Test::Comparison)),
        ([3, 0], 0, false, "1/n^2", Absolute(Test::Comparison)),
    ]);
}

/// `Σ_{j<n} 1/j²` tends to a positive number.
#[test]
fn sums_with_bounded_sums_and_powers_are_decided() {
    use Convergence::{Absolute, Divergent};
    assert_cases(&[
        ([0, 1], 0, false, "1/n", Divergent(Test::Comparison)),
        ([0, 1], 0, false, "1/n^2", Absolute(Test::Comparison)),
        ([2, 0], 1, false, "1/n^9", Divergent(Test::Comparison)),
        ([2, 0], -1, false, "n^9", Absolute(Test::Comparison)),
    ]);
}

/// The logarithm of `n` over `n` tends to zero, and the logarithm does not.
#[test]
fn alternating_sums_with_harmonic_numbers_are_decided() {
    use Convergence::{Conditional, Divergent};
    assert_cases(&[
        ([1, 0], 0, true, "1/n", Conditional(Test::Dirichlet)),
        ([1, 0], 0, true, "1", Divergent(Test::Terms)),
    ]);
}

fn difference(
    tower: &Tower<'_, Constants<'_, '_>>,
    a: &Element<Constant>,
    b: &Element<Constant>,
) -> Element<Constant> {
    a.subtract(tower.functions, b).unwrap()
}

/// `n H(n-1)` and `Σ_{j<n} H(j)` have the same leading term, and its
/// difference is not known from it.
#[test]
fn leading_terms_that_cancel_decide_nothing() {
    with_functions(&[], |f, read| {
        let mut tower = Tower::new(f, 1);
        let h = tower.adjoin_sum(&tower.rational(read("1/n")))?;
        let s = tower.adjoin_sum(&h.multiply(f, &tower.rational(read("1/n")))?)?;
        // s ~ log(n)²/2
        let square = h.multiply(f, &h)?;
        let twice = s.add(f, &s)?;
        let cancels = difference(&tower, &square, &twice);
        assert_eq!(decide(&tower, &cancels)?, Convergence::Undecided);
        Ok(())
    });
}

#[test]
fn leading_terms_that_stay_decide() {
    with_functions(&[], |f, read| {
        let mut tower = Tower::new(f, 1);
        let h = tower.adjoin_sum(&tower.rational(read("1/n")))?;
        let s = tower.adjoin_sum(&h.multiply(f, &tower.rational(read("1/n")))?)?;
        let stays = difference(&tower, &h.multiply(f, &h)?, &s);
        assert_eq!(
            decide(&tower, &stays)?,
            Convergence::Divergent(Test::Comparison)
        );
        Ok(())
    });
}
