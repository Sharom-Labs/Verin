use verin_summation::field::Field;
use verin_summation::infinite::hypergeometric::{Condition, Theorem};
use verin_summation::infinite::value_chain::{Limit, derive, verify};

use crate::support::{constant, with_functions};

fn assert_chain(
    theorem: Theorem,
    parameters: &[&str],
    expected: &[Theorem],
    open: Option<Theorem>,
) {
    with_functions(&["a", "b", "c"], |f, read| {
        let parameters: Vec<_> = parameters.iter().map(|text| constant(read, text)).collect();
        let chain = derive(f, theorem, &parameters)?.unwrap();
        let found: Vec<Theorem> = chain.links.iter().map(|link| link.theorem).collect();
        assert_eq!(found, expected);
        assert_eq!(chain.rests_on, open);
        for link in &chain.links {
            assert!(verify(f, link)?);
            // No part can be changed.
            let mut wrong = link.clone();
            wrong.relation.factor = f
                .constants
                .add(&wrong.relation.factor, &f.constants.one())?;
            assert!(!verify(f, &wrong)?);
            let mut wrong = link.clone();
            wrong.product.factors.pop();
            assert!(!verify(f, &wrong)?);
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: every link is checked against changes"]
fn a_theorem_follows_from_its_limit() {
    assert_chain(
        Theorem::Gauss,
        &["1/3", "2/5", "c"],
        &[Theorem::Gauss],
        None,
    );
}

#[test]
#[ignore = "slow: chains for six theorems with symbols only"]
fn theorems_follow_from_their_limits() {
    use Theorem::{Bailey, Dixon, Gauss, GaussSecond, Kummer, Watson, Whipple};
    assert_chain(Gauss, &["a", "b", "c"], &[Gauss], None);
    assert_chain(Bailey, &["a", "c"], &[Bailey], None);
    assert_chain(Kummer, &["a", "b"], &[Kummer], None);
    assert_chain(Whipple, &["a", "c", "b"], &[Whipple, Bailey], None);
    assert_chain(Dixon, &["a", "b", "c"], &[Dixon, Kummer], None);
    // Gauss's second theorem is not derived here, and that is said.
    assert_chain(Watson, &["a", "b", "c"], &[Watson], Some(GaussSecond));
}

/// For Gauss's theorem the boundary term vanishes exactly where the series
/// converges.
#[test]
#[ignore = "slow: derives a chain of theorems"]
fn the_region_of_a_chain_is_stated() {
    with_functions(&["a", "b", "c"], |f, read| {
        let parameters = ["1/3", "2/5", "c"].map(|text| constant(read, text));
        let chain = derive(f, Theorem::Gauss, &parameters)?.unwrap();
        assert_eq!(chain.links[0].limit, Limit::One);
        assert_eq!(
            chain.links[0].region,
            [Condition::PositiveRealPart(constant(read, "c - 11/15"))]
        );
        Ok(())
    });
}

/// The quotient `(a+2m)ₙ/(1+a-b+2m)ₙ` is bounded by one only for `b < 1`.
#[test]
#[ignore = "slow: a chain of two links with two symbols"]
fn the_bound_of_all_series_is_a_condition() {
    with_functions(&["a", "b"], |f, read| {
        let parameters = ["a", "b"].map(|text| constant(read, text));
        let chain = derive(f, Theorem::Kummer, &parameters)?.unwrap();
        for text in ["1 - b", "-b"] {
            let condition = Condition::PositiveRealPart(constant(read, text));
            assert!(chain.links[0].region.contains(&condition), "{text}");
        }
        Ok(())
    });
}

/// A number does not move, so there is no chain for one value alone.
#[test]
#[ignore = "slow: searches all limits"]
fn the_moving_parameter_is_a_symbol() {
    with_functions(&["a", "b"], |f, read| {
        let parameters = ["1/3", "2/5", "7/2"].map(|text| constant(read, text));
        assert!(derive(f, Theorem::Gauss, &parameters)?.is_none());
        Ok(())
    });
}
