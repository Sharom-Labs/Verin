use verin_summation::field::Field;
use verin_summation::infinite::hypergeometric::{Condition, Theorem};
use verin_summation::infinite::value_proof::{Limit, prove, verify};

use crate::support::{constant, with_functions};

fn assert_chain(theorem: Theorem, parameters: &[&str], chain: &[Theorem], open: Option<Theorem>) {
    with_functions(&["a", "b", "c"], |f, read| {
        let parameters: Vec<_> = parameters.iter().map(|text| constant(read, text)).collect();
        let proof = prove(f, theorem, &parameters)?.unwrap();
        let found: Vec<Theorem> = proof.links.iter().map(|link| link.theorem).collect();
        assert_eq!(found, chain);
        assert_eq!(proof.rests_on, open);
        for link in &proof.links {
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
fn theorems_are_proved_with_their_limits() {
    use Theorem::{Bailey, Dixon, Gauss, GaussSecond, Kummer, Watson, Whipple};
    assert_chain(Gauss, &["a", "b", "c"], &[Gauss], None);
    assert_chain(Bailey, &["a", "c"], &[Bailey], None);
    assert_chain(Kummer, &["a", "b"], &[Kummer], None);
    assert_chain(Whipple, &["a", "c", "b"], &[Whipple, Bailey], None);
    assert_chain(Dixon, &["a", "b", "c"], &[Dixon, Kummer], None);
    // Gauss's second theorem is not proved here, and that is said.
    assert_chain(Watson, &["a", "b", "c"], &[Watson], Some(GaussSecond));
}

/// For Gauss's theorem the boundary term vanishes exactly where the series
/// converges.
#[test]
fn the_region_of_a_proof_is_stated() {
    with_functions(&["a", "b", "c"], |f, read| {
        let parameters = ["a", "b", "c"].map(|text| constant(read, text));
        let proof = prove(f, Theorem::Gauss, &parameters)?.unwrap();
        assert_eq!(proof.links[0].limit, Limit::One);
        assert_eq!(
            proof.links[0].region,
            [Condition::PositiveRealPart(constant(read, "c - a - b"))]
        );
        Ok(())
    });
}

/// The quotient `(a+2m)ₙ/(1+a-b+2m)ₙ` is bounded by one only for `b < 1`.
#[test]
fn the_bound_of_all_series_is_a_condition() {
    with_functions(&["a", "b"], |f, read| {
        let parameters = ["a", "b"].map(|text| constant(read, text));
        let proof = prove(f, Theorem::Kummer, &parameters)?.unwrap();
        for text in ["1 - b", "-b"] {
            let condition = Condition::PositiveRealPart(constant(read, text));
            assert!(proof.links[0].region.contains(&condition), "{text}");
        }
        Ok(())
    });
}

/// A number does not move, so there is no proof for one value alone.
#[test]
fn the_moving_parameter_is_a_symbol() {
    with_functions(&["a", "b"], |f, read| {
        let parameters = ["a", "b", "7/2"].map(|text| constant(read, text));
        assert!(prove(f, Theorem::Gauss, &parameters)?.is_none());
        Ok(())
    });
}
