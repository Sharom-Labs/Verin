//! The reader of expansion certificates.

use verin_calculus::asymptotics::check::{Verdict, verify};
use verin_calculus::asymptotics::{Approach, Certificate};

use super::{complete, expansion, verdict};
use crate::engine::Ctx;
use crate::support::{declare, parse, with_ctx};

fn is_read_again(input: &str, count: usize) {
    assert_eq!(verdict(input, count), Verdict::Holds, "{input}");
}

#[test]
fn an_algebraic_expansion_is_read_again() {
    is_read_again("sqrt(x^2 + x) - x", 4);
}

#[test]
fn a_varying_power_is_read_again() {
    is_read_again("x^(1 + 1/x)", 3);
}

#[test]
fn a_logarithm_of_an_exponential_is_read_again() {
    is_read_again("log(exp(x) + x)", 3);
}

#[test]
fn an_iterated_logarithm_is_read_again() {
    is_read_again("log(log(x) + 1)", 3);
}

#[test]
#[ignore = "slow: series in several elements of a scale"]
fn expansions_in_several_elements_are_read_again() {
    is_read_again("1/(1 - 1/x - exp(-x))", 3);
    is_read_again("log(log(x^2 + 1))", 3);
    is_read_again("exp(sqrt(x^2 + x)) + x^7", 3);
}

/// Changes the certificate of an expansion and reads it again.
fn changed(change: impl Fn(&Ctx<'_>, &mut Certificate)) -> Verdict {
    let mut verdict = None;
    with_ctx(|ctx| {
        let found = expansion(ctx, "sqrt(x^2 + x) - x", Approach::Infinity, 3);
        let mut certificate = complete(found).certificate;
        change(ctx, &mut certificate);
        verdict = Some(verify(ctx, &certificate)?);
        Ok(())
    });
    verdict.unwrap()
}

#[test]
fn a_changed_term_is_refuted() {
    let wrong = changed(|ctx, c| c.terms[1].0 = parse(ctx, "1/8"));
    assert!(matches!(wrong, Verdict::Fails(_)));
}

#[test]
fn a_missing_term_is_refuted() {
    let missing = changed(|_, c| {
        c.terms.remove(1);
    });
    assert!(matches!(missing, Verdict::Fails(_)));
}

#[test]
fn a_missing_remainder_is_noticed() {
    assert_ne!(changed(|_, c| c.remainder = None), Verdict::Holds);
}

/// A scale whose elements are in the wrong order orders the terms wrongly.
#[test]
fn a_wrong_scale_is_refuted() {
    with_ctx(|ctx| {
        let input = "exp(x) + exp(x^2)";
        let mut certificate = complete(expansion(ctx, input, Approach::Infinity, 2)).certificate;
        let last = certificate.elements.len() - 1;
        certificate.elements.swap(last - 1, last);
        assert!(matches!(verify(ctx, &certificate)?, Verdict::Fails(_)));
        Ok(())
    });
}

/// Cancellation beyond all orders, and special functions, are not followed:
/// the reader says so instead of agreeing.
fn is_not_followed(input: &str) {
    assert!(
        matches!(verdict(input, 2), Verdict::NotCovered(_)),
        "{input}"
    );
}

#[test]
fn a_special_function_is_not_followed() {
    is_not_followed("log_gamma(x)");
}

#[test]
#[ignore = "slow: computes all terms before it gives up"]
fn cancellation_beyond_all_orders_is_not_followed() {
    is_not_followed("exp(x)*(exp(1/x - exp(-x)) - exp(1/x))");
}

/// Without `a ≠ 0` the statements are false for `a = 0`, or say nothing.
fn needs_its_condition(input: &str) {
    with_ctx(|ctx| {
        declare(ctx, &[("a", "Reals")]);
        let mut certificate = complete(expansion(ctx, input, Approach::Infinity, 2)).certificate;
        assert_eq!(verify(ctx, &certificate)?, Verdict::Holds, "{input}");
        certificate.conditions.clear();
        assert!(
            matches!(verify(ctx, &certificate)?, Verdict::NotCovered(_)),
            "{input}"
        );
        Ok(())
    });
}

#[test]
fn a_lost_condition_of_a_divisor_is_noticed() {
    needs_its_condition("1/(a*x + 1)");
}

#[test]
fn a_lost_condition_of_the_input_is_noticed() {
    needs_its_condition("(x/a + 1)*(a/x + 2)");
}
