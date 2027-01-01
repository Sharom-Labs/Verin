//! Method selection, strategies, and budgets.
use crate::support::*;
use verin::*;

#[test]
fn a_selection_narrows_the_methods() {
    let input = "sin(x)^2 + cos(x)^2 + exp(x)*exp(y)";
    let only_trig = SimplifyOptions {
        method: methods(&["trig"]),
        ..SimplifyOptions::default()
    };
    assert_eq!(simplified_with(&[], input, only_trig), "exp(x)·exp(y) + 1");
    let without_trig = SimplifyOptions {
        method_exclude: methods(&["trig"]),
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
            time_budget: Some(std::time::Duration::ZERO),
            ..Options::default()
        };
        let (result, report) = verin_simplification::simplify_with_report(ctx, e, &options)?;
        assert_eq!(result, e);
        assert!(report.budget_exhausted);
        let (_, report) = verin_simplification::simplify_with_report(ctx, e, &Options::default())?;
        assert!(!report.budget_exhausted);
        assert_eq!(
            report
                .steps
                .iter()
                .map(|s| s.method.as_ref())
                .collect::<Vec<_>>(),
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

#[test]
#[ignore = "slow: searches with the full set of built-in rules"]
fn search_finishes_a_compact_angle_contraction_within_its_time_budget() {
    with_ctx(|ctx| {
        let input = parse(ctx, "sin(x+y) + sin(x-y)");
        let options = SimplifyOptions {
            strategy: SimplifyStrategy::Search,
            budget: Some(Budget::Time(std::time::Duration::from_millis(300))),
            ..Default::default()
        };
        assert_eq!(ctx.simplify(input, options)?, parse(ctx, "2*sin(x)*cos(y)"));
        Ok(())
    });
}

#[test]
#[ignore = "slow: checks the time budget of a high-multiplicity pole"]
fn a_wave_residual_with_a_repeated_pole_finishes_within_budget() {
    with_ctx(|ctx| {
        let a = "exp(I*(3*x+2))";
        let b = "exp(I*(-3*x-2))";
        let sum = format!("({a}+{b})");
        let diff = format!("({a}-{b})");
        let input = parse(
            ctx,
            &format!("-4*I*{sum}^3/{diff}^5 + 4*I*{sum}/{diff}^3 + 16*I*{sum}/{diff}^5"),
        );
        let expected = ctx.guarded(parse(ctx, "0"), &[parse(ctx, &format!("{diff} != 0"))])?;
        let options = SimplifyOptions {
            budget: Some(Budget::Time(std::time::Duration::from_millis(60))),
            ..Default::default()
        };
        let answer = ctx.simplify(input, options)?;
        assert_eq!(
            answer,
            expected,
            "{} != {}",
            text(ctx, answer),
            text(ctx, expected)
        );
        Ok(())
    });
}

use verin_simplification::Options;

#[test]
fn a_zero_duration_returns_the_input_without_trying_search() {
    with_ctx(|ctx| {
        let e = parse(ctx, "(x + 1)^2 - x^2");
        let options = Options {
            strategy: verin_simplification::Strategy::Search,
            time_budget: Some(std::time::Duration::ZERO),
            ..Options::default()
        };
        let (result, report) = verin_simplification::simplify_with_report(ctx, e, &options)?;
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
            verin_simplification::simplify_with_report(ctx, input, &Options::default())?;
        assert_eq!(actual, combined);
        let add = verin_kernel::BuiltinFunction::Add.id();
        let options = Options {
            weights: vec![(add, 3)],
            ..Options::default()
        };
        let (actual, _) = verin_simplification::simplify_with_report(ctx, input, &options)?;
        assert_eq!(actual, input);
        Ok(())
    });
}

#[test]
fn workspace_timeout_is_not_swallowed_as_an_operation_budget() {
    use std::{sync::Arc, time::Duration};

    let test = verin_test_support::start();
    let workspace = Workspace::new(verin::registry());
    test.track_engine_memory(workspace.engine_memory());
    let settings = Arc::new(Settings::default());
    let limit = Duration::from_secs(1);
    // The callback advances the clock while a candidate is being scored.
    // The same work expires only the operation in the first run, and both
    // clocks in the second. The workspace interruption must still be visible
    // to the caller, as an incomplete operation rather than a report.
    for time_limit in [None, Some(limit)] {
        let clock = Clock::Fake(Default::default());
        let Clock::Fake(fake) = &clock else {
            unreachable!()
        };
        let run = Run::new(
            Limits {
                time_limit,
                ..Limits::default()
            },
            clock.clone(),
            CancelToken::new(),
            workspace.engine_memory().clone(),
            1,
        );
        let result: Result<(), Error> = workspace.run(settings.clone(), &run, |ctx| {
            let input = parse(ctx, "sin(x)^2 + cos(x)^2");
            let fake = fake.clone();
            let cost = Cost::measure(move |ctx, e| {
                if matches!(ctx.view(e)?, NodeView::Integer(_)) {
                    fake.advance(limit);
                }
                verin_simplification::size(ctx, e)
            });
            let report = ctx.simplify_report(
                input,
                SimplifyReportOptions {
                    method: methods(&["trig.matching"]),
                    budget: Some(Budget::Time(limit)),
                    cost: Some(cost),
                    ..SimplifyReportOptions::default()
                },
            )?;
            assert!(report.budget_exhausted);
            assert_eq!(report.result, input);
            Ok(())
        });
        if time_limit.is_none() {
            result.unwrap();
        } else {
            let error = result.unwrap_err();
            let ErrorKind::Incomplete { parts, .. } = error.kind else {
                panic!("expected an incomplete report: {error:?}");
            };
            let [part] = parts.as_slice() else {
                panic!("expected one interrupted operation: {parts:?}");
            };
            assert_eq!(part.reason, "time_limit");
        }
    }
    drop(workspace);
    test.finish();
}

#[test]
fn an_expired_exploration_does_not_publish_its_candidate() {
    assert_expired_exploration(
        SimplifyStrategy::Search,
        Some(SimplifyReportStrategy::Search),
    );
}

#[test]
fn an_expired_portfolio_report_keeps_the_incumbent() {
    assert_expired_exploration(
        SimplifyStrategy::Portfolio,
        Some(SimplifyReportStrategy::Portfolio),
    );
}

#[test]
fn an_expired_search_publishes_one_incomplete_part() {
    assert_expired_exploration(SimplifyStrategy::Search, None);
}

#[test]
fn an_expired_portfolio_publishes_one_incomplete_part() {
    assert_expired_exploration(SimplifyStrategy::Portfolio, None);
}

fn assert_expired_exploration(strategy: SimplifyStrategy, report: Option<SimplifyReportStrategy>) {
    use std::{sync::Arc, time::Duration};

    let test = verin_test_support::start();
    let workspace = Workspace::new(verin::registry());
    test.track_engine_memory(workspace.engine_memory());
    let deadline = Duration::from_secs(1);
    let Clock::Fake(clock) = Clock::Fake(Default::default()) else {
        unreachable!()
    };
    let run = Run::new(
        Limits::default(),
        Clock::Fake(clock.clone()),
        CancelToken::new(),
        workspace.engine_memory().clone(),
        1,
    );
    workspace
        .run(Arc::new(Settings::default()), &run, |ctx| {
            let input = parse(ctx, "sin(y)^2+cos(y)^2+2*(a+b)");
            let incumbent = parse(ctx, "1+2*(a+b)");
            // Prefer a larger distributed form, which the passes do
            // not propose for this product. Expire while scoring it.
            let expanded = parse(ctx, "1+2*a+2*b");
            let cost = Cost::measure(move |ctx, expr| {
                if expr == expanded {
                    clock.advance(deadline);
                    return Ok(0);
                }
                verin_simplification::size(ctx, expr)
            });
            if let Some(strategy) = report {
                let report = ctx.simplify_report(
                    input,
                    SimplifyReportOptions {
                        method: methods(&["trig.matching", "rational"]),
                        budget: Some(Budget::Time(deadline)),
                        cost: Some(cost),
                        strategy,
                        ..Default::default()
                    },
                )?;
                assert!(report.budget_exhausted);
                assert_eq!(report.result, incumbent, "{}", text(ctx, report.result));
                assert!(
                    report
                        .steps
                        .iter()
                        .all(|step| step.method == "trig.matching"
                            || (!step.accepted && step.after.is_none()))
                );
            } else {
                let stopped = ctx.simplify(
                    input,
                    SimplifyOptions {
                        method: methods(&["trig.matching", "rational"]),
                        budget: Some(Budget::Time(deadline)),
                        cost: Some(cost),
                        strategy,
                        ..Default::default()
                    },
                )?;
                let partial = ctx.force(stopped)?;
                assert_eq!(partial, incumbent, "{}", text(ctx, partial));
                let parts = ctx.incomplete_parts(stopped, Default::default())?;
                let [part] = parts.as_slice() else {
                    panic!("expected one incomplete part: {parts:?}")
                };
                assert_eq!(part.part, stopped);
                assert_eq!(part.reason, "time_limit");
            }
            Ok::<_, Error>(())
        })
        .unwrap();
    drop(workspace);
    test.finish();
}

#[test]
fn checked_custom_methods_require_an_independent_equality() {
    with_ctx(|ctx| {
        let input = parse(ctx, "sin(x)^2+cos(x)^2");
        for candidate in ["1", "2"] {
            let output = parse(ctx, candidate);
            let rule = ctx.rule(input, output, RuleOptions::default())?;
            let options = SimplifyOptions {
                method: methods(&["custom"]),
                method_custom: Some(vec![("candidate".into(), CustomMethod::rules(vec![rule]))]),
                checked: true,
                ..SimplifyOptions::default()
            };
            let result = ctx.simplify(input, options);
            if candidate == "1" {
                assert_eq!(result?, output);
            } else {
                assert!(matches!(
                    result,
                    Err(Error {
                        kind: ErrorKind::InsufficientEvidence,
                        ..
                    })
                ));
            }
        }
        Ok(())
    });
}

#[test]
fn custom_rules_leave_bound_symbols_alone() {
    with_ctx(|ctx| {
        declare(
            ctx,
            &[("x", "Complexes"), ("f", "Functions(Complexes, ())")],
        );
        let x = parse(ctx, "x");
        let rule = ctx.rule(x, parse(ctx, "3"), RuleOptions::default())?;
        let options = SimplifyOptions {
            method: methods(&["custom"]),
            method_custom: Some(vec![("three".into(), CustomMethod::rules(vec![rule]))]),
            ..SimplifyOptions::default()
        };
        // The rule is about the free `x`, not the variable of the limit.
        let limit = ctx.registry().function("limit").unwrap();
        let bound = ctx.construct(limit, &[parse(ctx, "f(x)"), x, parse(ctx, "0")])?;
        assert_eq!(ctx.simplify(bound, options.clone())?, bound);
        let free = parse(ctx, "f(x)");
        assert_eq!(ctx.simplify(free, options)?, parse(ctx, "f(3)"));
        Ok(())
    });
}
