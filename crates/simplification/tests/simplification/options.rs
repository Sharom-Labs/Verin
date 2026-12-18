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

#[test]
fn a_zero_duration_returns_the_input_without_trying_search() {
    with_ctx(|ctx| {
        let e = parse(ctx, "(x + 1)^2 - x^2");
        let options = Options {
            strategy: cedar_simplification::Strategy::Search,
            time_budget: Some(std::time::Duration::ZERO),
            ..Options::default()
        };
        let (result, report) = cedar_simplification::simplify_with_report(ctx, e, &options)?;
        assert_eq!(result, e);
        assert!(report.budget_exhausted);
        assert!(report.steps.is_empty());
        Ok(())
    });
}

#[test]
fn function_weights_can_keep_separate_exponentials() {
    with_ctx(|ctx| {
        let input = parse(ctx, "exp(x)*exp(y)");
        let combined = parse(ctx, "exp(x + y)");
        let (actual, _) =
            cedar_simplification::simplify_with_report(ctx, input, &Options::default())?;
        assert_eq!(actual, combined);
        let add = cedar_kernel::BuiltinFunction::Add.id();
        let options = Options {
            weights: vec![(add, 3)],
            ..Options::default()
        };
        let (actual, _) = cedar_simplification::simplify_with_report(ctx, input, &options)?;
        assert_eq!(actual, input);
        Ok(())
    });
}
