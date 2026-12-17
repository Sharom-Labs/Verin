//! Method selection, strategies, and budgets.
use crate::support::*;
use cedar::*;

#[test]
fn a_selection_narrows_the_methods() {
    let input = "sin(x)^2 + cos(x)^2 + exp(x)*exp(y)";
    let only_trig = SimplifyOptions {
        method: methods(&["trig"]),
        ..SimplifyOptions::default()
    };
    assert_eq!(simplified_with(&[], input, only_trig), "exp(x)·exp(y) + 1");
    let without_trig = SimplifyOptions {
        method_exclude: methods(&["trig.matching"]),
        ..SimplifyOptions::default()
    };
    assert_eq!(
        simplified_with(&[], input, without_trig),
        "exp(x + y) + cos(x)² + sin(x)²"
    );
}

#[test]
fn unknown_or_empty_selections_raise_with_suggestions() {
    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        let options = SimplifyOptions {
            method: methods(&["trgi"]),
            ..SimplifyOptions::default()
        };
        let error = ctx.simplify(x, options).unwrap_err();
        assert!(
            error.message.contains("did you mean \"trig\""),
            "{}",
            error.message
        );
        let options = SimplifyOptions {
            method: methods(&[]),
            ..SimplifyOptions::default()
        };
        assert!(ctx.simplify(x, options).is_err());
        let options = SimplifyOptions {
            method_exclude: methods(&["auto"]),
            ..SimplifyOptions::default()
        };
        assert!(ctx.simplify(x, options).is_err());
        Ok(())
    })
}

#[test]
fn a_budget_returns_the_best_form_so_far() {
    with_ctx(|ctx| {
        let e = parse(ctx, "sin(x)^2 + cos(x)^2 + (y^2 - 1)/(y - 1)");
        let options = Options {
            budget: Some(0),
            ..Options::default()
        };
        let (result, report) = cedar_simplification::simplify_with_report(ctx, e, &options)?;
        assert_eq!(result, e);
        assert!(report.budget_exhausted);
        let (_, report) = cedar_simplification::simplify_with_report(ctx, e, &Options::default())?;
        assert!(!report.budget_exhausted);
        assert_eq!(
            report.steps.iter().map(|s| s.method).collect::<Vec<_>>(),
            ["trig.matching", "rational"]
        );
        Ok(())
    })
}

#[test]
fn search_is_never_larger_than_the_passes() {
    let options = SimplifyOptions {
        strategy: SimplifyStrategy::Search,
        ..SimplifyOptions::default()
    };
    assert_eq!(simplified_with(&[], "(x + 1)^2 - x^2", options), "2·x + 1");
}

use cedar_simplification::Options;
