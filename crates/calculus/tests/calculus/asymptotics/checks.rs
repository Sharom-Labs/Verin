//! The reader of expansion certificates.

use verin_calculus::asymptotics::Approach;
use verin_calculus::asymptotics::check::{Verdict, verify};

use super::{complete, expansion, verdict};
use crate::engine::*;
use crate::support::{declare, parse, with_ctx};

#[test]
fn expansions_of_exp_log_functions_are_proved() {
    for (input, count) in [
        ("1/(1 - 1/x - exp(-x))", 3),
        ("log(log(x^2 + 1))", 3),
        ("x^(1 + 1/x)", 3),
        ("sqrt(x^2 + x) - x", 4),
        ("exp(sqrt(x^2 + x)) + x^7", 3),
        ("log(exp(x) + x)", 3),
    ] {
        assert_eq!(verdict(input, count), Verdict::Holds, "{input}");
    }
}

#[test]
fn a_changed_term_is_refuted() {
    with_ctx(|ctx| {
        let input = "sqrt(x^2 + x) - x";
        let found = complete(expansion(ctx, input, Approach::Infinity, 3));
        let mut wrong = found.certificate.clone();
        wrong.terms[1].0 = parse(ctx, "1/8");
        assert!(matches!(verify(ctx, &wrong)?, Verdict::Fails(_)));
        let mut missing = found.certificate.clone();
        missing.terms.remove(1);
        assert!(matches!(verify(ctx, &missing)?, Verdict::Fails(_)));
        let mut exact = found.certificate;
        exact.remainder = None;
        assert_ne!(verify(ctx, &exact)?, Verdict::Holds);
        Ok(())
    });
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
#[test]
fn what_is_not_followed_is_not_accepted() {
    for input in ["exp(x)*(exp(1/x - exp(-x)) - exp(1/x))", "log_gamma(x)"] {
        assert!(
            matches!(verdict(input, 2), Verdict::NotCovered(_)),
            "{input}"
        );
    }
}

/// Without `a ≠ 0` the statements are false for `a = 0`, or say nothing.
#[test]
fn a_lost_condition_is_noticed() {
    with_ctx(|ctx| {
        declare(ctx, &[("a", "Reals")]);
        for input in ["1/(a*x + 1)", "(x/a + 1)*(a/x + 2)"] {
            let mut certificate =
                complete(expansion(ctx, input, Approach::Infinity, 3)).certificate;
            assert_eq!(verify(ctx, &certificate)?, Verdict::Holds, "{input}");
            certificate.conditions.clear();
            assert!(
                matches!(verify(ctx, &certificate)?, Verdict::NotCovered(_)),
                "{input}"
            );
        }
        Ok(())
    });
}
