//! `method="rubi"`: Rubi's rules certified in Lean (OpenSymbolicRules).
//! Every test here loads the pinned rules once per process (tens of
//! milliseconds in test builds), so all are in the slow tier.

use crate::engine::*;
use crate::support::*;
use verin_checking::{RecordedStep, record};

const REAL: &[(&str, &str)] = &[("x", "Reals"), ("a", "Reals"), ("b", "Reals")];

fn rubi(symbols: &[(&str, &str)], input: &str) -> String {
    with_plain_ctx(|ctx| {
        declare(ctx, symbols);
        let e = parse(ctx, input);
        Ok(text(ctx, integrate_with(ctx, e, "x", "rubi")?))
    })
}

/// The answer, its evidence, and the theorems its certificate cites.
fn certified(symbols: &[(&str, &str)], input: &str) -> (String, EvidenceLevel, Vec<String>) {
    with_plain_ctx(|ctx| {
        declare(ctx, symbols);
        let e = parse(ctx, input);
        let x = parse(ctx, "x");
        let (answer, recording) = record(ctx, |ctx| integrate_with(ctx, e, "x", "rubi"));
        let answer = answer?;
        let cites = recording
            .steps()
            .into_iter()
            .filter_map(|s| match s {
                RecordedStep::Operation(op) => op.certificate,
                _ => None,
            })
            .flat_map(|c| c.cites.into_iter().map(|t| t.0.to_string()))
            .collect();
        let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
        let level = check(
            ctx,
            &[Value::Expr(e), Value::Expr(x), Value::Text("rubi".into())],
            &Value::Expr(answer),
        )?;
        Ok((text(ctx, answer), level, cites))
    })
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn real_answers_differentiate_back_and_cite_the_osr_theorems() {
    for (input, answer, theorem) in [
        ("x^3", "x⁴/4", "OSR.Integration.power_real"),
        ("sin(x)", "-cos(x)", "OSR."),
        // Real log's rule speaks only where x > 0: the answer says so.
        (
            "log(x)",
            "-x + x·log(x)  (x > 0)",
            "OSR.Integration.logMonomial_real",
        ),
        ("x*sin(x)", "-x·cos(x) + sin(x)", "OSR."),
        ("sin(x)^2", "x/2 - sin(2·x)/4", "OSR."),
    ] {
        let (found, level, cites) = certified(REAL, input);
        assert_eq!(found, answer, "{input}");
        assert!(
            matches!(level, EvidenceLevel::VerinProved),
            "{input}: {level:?}"
        );
        assert!(
            cites
                .iter()
                .any(|c| c == "Verin.Rules.antiderivativeCertificate")
        );
        assert!(
            cites
                .iter()
                .any(|c| c.starts_with(theorem) && c.ends_with("_real")),
            "{input}: {cites:?}"
        );
        assert!(
            cites
                .iter()
                .all(|c| !c.starts_with("OSR.") || c.ends_with("_real")),
            "{cites:?}"
        );
    }
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn a_missing_factor_can_be_a_zero_power_in_a_certified_reduction() {
    // The third affine factor in the rule may have exponent zero. The
    // two-factor product still has a complete, exact antiderivative.
    let input = "(x+3)^5*(2*x-1)^4";
    with_plain_ctx(|ctx| {
        declare(ctx, REAL);
        let e = parse(ctx, input);
        let answer = integrate_with(ctx, e, "x", "rubi")?;
        assert!(ctx.is_complete(answer, IsCompleteOptions::default())?);
        Ok(())
    });
    let (_, level, cites) = certified(REAL, input);
    assert_eq!(level, EvidenceLevel::VerinProved);
    assert!(
        cites
            .iter()
            .any(|c| c.starts_with("OSR.") && c.ends_with("_real"))
    );
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn a_residual_chain_keeps_its_domain_and_theorems() {
    // Reduction of a log power repeats the same rule and terminates at a
    // different one. The chain applies on the positive real axis only.
    let (answer, level, cites) = certified(REAL, "log(x)^5");
    assert_eq!(level, EvidenceLevel::VerinProved);
    assert!(!answer.contains("integral("), "{answer}");
    assert!(answer.contains("x > 0"), "{answer}");
    assert!(
        cites
            .iter()
            .any(|c| c == "OSR.IntegrationRec.logLinPow_real"),
        "{cites:?}"
    );
    assert!(
        cites
            .iter()
            .any(|c| c == "OSR.Integration.logMonomial_real"),
        "{cites:?}"
    );
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn an_undecided_condition_on_a_parameter_splits_the_cases() {
    // (a + b·x)^5 needs b ≠ 0, unknown for a real symbol b: the answer
    // holds for b ≠ 0, and b = 0 is integrated again.
    let (answer, level, _) = certified(REAL, "(a+b*x)^5");
    assert_eq!(
        answer,
        "Piecewise((x·a⁵, b = 0), otherwise=(b·x + a)⁶/(6·b))"
    );
    assert_ne!(level, EvidenceLevel::Failed);
    assert_eq!(rubi(REAL, "(2+3*x)^5"), "(3·x + 2)⁶/18");
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn a_case_branch_left_open_by_a_rule_is_closed_by_the_algorithms() {
    // Rubi 1.2.1.3 #1214. In one parameter case a Hermite reduction leaves
    // an integral unevaluated, while the algorithms integrate that case
    // completely: the branch keeps the complete answer.
    let (answer, level, _) = certified(
        &[
            ("x", "Reals"),
            ("A", "Reals"),
            ("B", "Reals"),
            ("b", "Reals"),
            ("c", "Reals"),
            ("d", "Reals"),
            ("e", "Reals"),
        ],
        "(A+B*x)*(d+e*x)^(5/2)*(b*x+c*x^2)",
    );
    assert!(!answer.contains("integral("), "{answer}");
    assert_eq!(level, EvidenceLevel::NumericallyChecked);
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn auto_completes_what_rubi_alone_completes() {
    // Rubi 1.1.1.2 #1080. No algorithm integrates it, and the quick Rubi
    // search runs out of budget; with the budget of `method="rubi"` the
    // search on the whole input completes it.
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let e = parse(ctx, "sqrt(1+x)/(1-x)^(13/2)");
        for method in ["rubi", "auto"] {
            let answer = integrate_with(ctx, e, "x", method)?;
            assert!(
                ctx.is_complete(answer, IsCompleteOptions::default())?,
                "{method}: {}",
                text(ctx, answer)
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn a_residual_filled_by_a_change_of_coordinates_completes_the_chain() {
    // A 1.1.1.3 recurrence lowers the power of `a + b x`. The remaining
    // integral now also completes on its own and must retain the real chart
    // and the pole, whichever reduction closes the chain.
    for input in ["1/(sqrt(x)*(a+b*x)^2)", "1/(sqrt(x)*(a+b*x))"] {
        let (answer, level, cites) = certified(REAL, input);
        assert!(!answer.contains("integral("), "{answer}");
        assert_eq!(level, EvidenceLevel::NumericallyChecked, "{answer}");
        assert!(cites.iter().any(|c| c.starts_with("OSR.")), "{cites:?}");
        with_plain_ctx(|ctx| {
            declare(ctx, REAL);
            let primitive = integrate_with(ctx, parse(ctx, input), "x", "rubi")?;
            let at = |values: &[(&str, &str)]| {
                let replacements = values
                    .iter()
                    .map(|(symbol, value)| (parse(ctx, symbol), parse(ctx, value)))
                    .collect::<Vec<_>>();
                ctx.force(ctx.substitute(primitive, &replacements, Default::default())?)
            };
            for point in ["-1", "0", "1"] {
                match at(&[("x", point), ("a", "-1"), ("b", "1")]) {
                    Err(error) => {
                        assert!(matches!(error.kind, ErrorKind::Undefined { .. }), "{error}")
                    }
                    Ok(value) => {
                        let NodeView::Guarded { conditions, .. } = ctx.view(value)? else {
                            panic!(
                                "{input} must be undefined at x = {point}: {}",
                                text(ctx, value)
                            );
                        };
                        let decisions = conditions
                            .iter()
                            .map(|&condition| verin_core_functions::decide(ctx, condition))
                            .collect::<Result<Vec<_>, _>>()?;
                        assert!(
                            decisions.contains(&Truth::False),
                            "{input} at x={point}: {decisions:?}"
                        );
                    }
                }
            }
            Ok(())
        });
    }
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn a_power_of_a_product_splits_off_a_locally_constant_factor() {
    // Rubi 6.1.5 #153 and 1.1.3.2: `(a sinh⁴ x)^(3/2)` is
    // `(a sinh⁴ x)^(3/2) / sinh⁶ x` times `sinh⁶ x`, and that ratio is
    // constant wherever `sinh x ≠ 0`; likewise `(b (a + b x)³)^(1/2)` and,
    // through its repeated factor, the perfect square of 1.2.1.1.
    for (input, pole) in [
        ("(a*sinh(x)^4)^(3/2)", "sinh(x) ≠ 0"),
        ("x*(b*(a+b*x)^3)^(1/2)", "b·x + a ≠ 0"),
        ("(a^2+2*a*b*x+b^2*x^2)^(5/2)", "b·x + a ≠ 0"),
    ] {
        let (answer, level, _) = certified(REAL, input);
        assert!(!answer.contains("integral("), "{input}: {answer}");
        assert!(answer.contains(pole), "{input}: {answer}");
        assert_eq!(
            level,
            EvidenceLevel::NumericallyChecked,
            "{input}: {answer}"
        );
    }
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn a_nonzero_condition_is_solved_for_a_parameter() {
    // ∫ 1/√(a + b x + c x²) needs b² − 4ac ≠ 0, solved for a where c ≠ 0;
    // c = 0 comes first. The generic answer holds under both. At
    // a = b²/(4c) the radicand is (2cx + b)²/(4c), and its repeated factor
    // splits off a locally constant ratio.
    let answer = rubi(
        &[
            ("x", "Reals"),
            ("a", "Reals"),
            ("b", "Reals"),
            ("c", "Reals"),
        ],
        "1/sqrt(a+b*x+c*x^2)",
    );
    assert!(
        answer.starts_with(
            "Piecewise((x/√a, c = 0 ∧ b = 0), ((2·√(b·x + a)/b  (b·x + a > 0)), c = 0), (((2·c·x + b)·"
        ),
        "{answer}"
    );
    assert!(answer.contains("a = b²/(4·c)"), "{answer}");
    assert!(!answer.contains("integral("), "{answer}");
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn real_rules_need_real_parameters() {
    // sin(c + d·x) over ℝ: with a complex d the real theorem says nothing.
    assert_eq!(
        rubi(&[("x", "Reals"), ("d", "Complexes")], "sin(d*x)"),
        "integral(sin(d·x), x)"
    );
    // With a real d, the rule's condition d ≠ 0 splits the cases.
    let (answer, level, cites) = certified(&[("x", "Reals"), ("d", "Reals")], "sin(d*x)");
    assert_eq!(answer, "Piecewise((0, d = 0), otherwise=-cos(d·x)/d)");
    assert_eq!(level, EvidenceLevel::NumericallyChecked);
    assert!(
        cites
            .iter()
            .any(|c| c.starts_with("OSR.") && c.ends_with("_real"))
    );
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn a_complex_variable_uses_only_rules_certified_over_the_complex_numbers() {
    // ∫ log(x) = x log x − x is refuted over ℂ (the cut); a rule certified
    // over ℂ leads to an answer that carries the cut as a guard.
    let (answer, level, cites) = certified(&[], "log(x)");
    assert_eq!(answer, "x·(log(x) - 1)  (¬(x ∈ NonpositiveReals), x ≠ 0)");
    assert_eq!(level, EvidenceLevel::VerinProved);
    let osr: Vec<&String> = cites.iter().filter(|c| c.starts_with("OSR.")).collect();
    assert!(
        !osr.is_empty() && osr.iter().all(|c| c.ends_with("_complex")),
        "{cites:?}"
    );
    assert_eq!(rubi(&[], "x^3"), "x⁴/4");
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn a_misspelled_method_lists_rubi() {
    with_plain_ctx(|ctx| {
        let e = parse(ctx, "x");
        let x = parse(ctx, "x");
        let error = ctx.call_named(
            "integrate",
            &[Value::Expr(e), Value::Expr(x), Value::Text("rubbi".into())],
        );
        assert!(format!("{:?}", error.unwrap_err()).contains("rubi"));
        Ok(())
    });
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn a_chain_on_an_empty_real_region_does_not_complete_the_integral() {
    // A real arcosh rule requires a*x > 1, but its square-root denominator
    // requires |a*x| < 1. The former false success had no point at which to
    // apply. A future rule on a nonempty region may legitimately solve it.
    with_plain_ctx(|ctx| {
        declare(ctx, REAL);
        let e = parse(ctx, "x^3*arcosh(a*x)^2/sqrt(1-a^2*x^2)");
        let answer = integrate_with(ctx, e, "x", "rubi")?;
        if ctx.is_complete(answer, IsCompleteOptions::default())? {
            let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
            let level = check(
                ctx,
                &[Value::Expr(e), Value::Expr(parse(ctx, "x"))],
                &Value::Expr(answer),
            )?;
            assert!(matches!(level, EvidenceLevel::NumericallyChecked));
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn circular_square_normalization_exposes_rules_without_losing_poles() {
    with_plain_ctx(|ctx| {
        declare(ctx, REAL);
        let x = parse(ctx, "x");
        let identity = ctx.registry().checkers(ctx.operation("simplify").unwrap())[0];
        for (input, normal) in [
            ("1 + tan(x)^2", "1/cos(x)^2"),
            ("cos(x)^3-cos(x)^5", "cos(x)^3*sin(x)^2"),
        ] {
            assert_eq!(
                identity(
                    ctx,
                    &[Value::Expr(parse(ctx, input))],
                    &Value::Expr(parse(ctx, normal))
                )?,
                EvidenceLevel::VerinProved,
                "{input}"
            );
        }
        let checker = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
        for (input, pole, proof) in [
            ("1/(1-cos(x)^2)", "sin(x) != 0", EvidenceLevel::VerinProved),
            (
                "cos(x)*tan(x)/(1-cos(x)^2)",
                "cos(x) != 0",
                EvidenceLevel::NumericallyChecked,
            ),
        ] {
            let e = parse(ctx, input);
            let answer = integrate_with(ctx, e, "x", "rubi")?;
            assert!(
                ctx.is_complete(answer, IsCompleteOptions::default())?,
                "{input}"
            );
            let NodeView::Guarded { conditions, .. } = ctx.view(answer)? else {
                panic!("{input}: the primitive lost its original domain");
            };
            assert!(conditions.contains(&parse(ctx, pole)), "{input}");
            assert_eq!(
                checker(ctx, &[Value::Expr(e), Value::Expr(x)], &Value::Expr(answer))?,
                proof,
                "{input}"
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn a_neutral_factor_can_expose_an_already_proved_real_power_recurrence() {
    // Rubi 1.1.1.2 #1080 has two explicit factors, not the three of the
    // reducing rule. The omitted factor does not extend the theorem's domain.
    let input = "sqrt(1+x)/(1-x)^(13/2)";
    let (answer, level, cites) = certified(REAL, input);
    assert_eq!(level, EvidenceLevel::NumericallyChecked, "{answer}");
    assert!(
        answer.contains("x + 1 > 0") && answer.contains("-x + 1 > 0"),
        "{answer}"
    );
    assert!(
        cites
            .iter()
            .any(|name| name.starts_with("OSR.FractionalPower.rubi1113") && name.ends_with("_real")),
        "{cites:?}"
    );
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn a_binomial_chain_differentiates_exactly_and_keeps_its_pole() {
    // Check the generic and exceptional parameter branches, not how many
    // different recurrence theorems happened to produce the primitive.
    let input = "(a+b*x^2)^5/x^7";
    with_plain_ctx(|ctx| {
        declare(ctx, REAL);
        let e = parse(ctx, input);
        let x = parse(ctx, "x");
        let answer = integrate_with(ctx, e, "x", "rubi")?;
        assert!(ctx.is_complete(answer, IsCompleteOptions::default())?);
        let NodeView::Guarded { conditions, .. } = ctx.view(answer)? else {
            panic!("the primitive must retain its pole");
        };
        assert!(conditions.contains(&parse(ctx, "x != 0")));

        declare(ctx, &[("t", "PositiveReals")]);
        let t = parse(ctx, "t");
        let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
        for (a, b) in [("2", "3"), ("2", "0"), ("0", "3"), ("0", "0")] {
            let parameters = [
                (parse(ctx, "a"), parse(ctx, a)),
                (parse(ctx, "b"), parse(ctx, b)),
            ];
            for (at, orientation) in [(t, "1"), (parse(ctx, "-t"), "-1")] {
                let specialize = |e| {
                    let value = ctx.substitute(e, &parameters, Default::default())?;
                    ctx.substitute(value, &[(x, at)], Default::default())
                };
                let result = specialize(answer)?;
                let integrand = ctx.multiply(parse(ctx, orientation), specialize(e)?)?;
                assert_eq!(
                    check(
                        ctx,
                        &[Value::Expr(integrand), Value::Expr(t)],
                        &Value::Expr(result)
                    )?,
                    EvidenceLevel::VerinProved,
                    "a={a}, b={b}, orientation {orientation}: {}",
                    text(ctx, result)
                );
            }
        }
        Ok(())
    });
    let (_, level, cites) = certified(REAL, input);
    assert_eq!(level, EvidenceLevel::NumericallyChecked);
    assert!(
        cites
            .iter()
            .any(|c| c.starts_with("OSR.") && c.ends_with("_real")),
        "{cites:?}"
    );
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn an_expensive_reduction_does_not_starve_a_quartic_substitution() {
    // Rubi 1.2.2.2 #844: substituting x² leaves a rational residual.
    let symbols = &[
        ("x", "Reals"),
        ("a", "Reals"),
        ("b", "Reals"),
        ("c", "Reals"),
    ];
    on_worker_stack(|| {
        with_plain_ctx(|ctx| {
            declare(ctx, symbols);
            let e = parse(ctx, "(a+b*x^2+c*x^4)^3/x");
            let answer = verin_integration::rubi_survey::integrate_at_depth(
                ctx,
                e,
                parse(ctx, "x"),
                "rubi",
                Some(64),
            )?;
            assert!(ctx.is_complete(answer, IsCompleteOptions::default())?);
            let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
            let level = check(
                ctx,
                &[Value::Expr(e), Value::Expr(parse(ctx, "x"))],
                &Value::Expr(answer),
            )?;
            assert!(matches!(level, EvidenceLevel::NumericallyChecked));
            Ok(())
        })
    });
}

/// Coverage over Rubi's own test problems (not a test: a measurement).
/// `VERIN_RUBI_PROBLEMS` names a file of `id<TAB>symbols<TAB>integrand`
/// lines (symbols real, `x` real); prints one line per problem and a summary.
/// `VERIN_RUBI_SECONDS` sets the time limit per problem (default 2).
#[test]
#[ignore = "measurement: run by hand with VERIN_RUBI_PROBLEMS"]
fn coverage_on_rubi_problems() {
    use std::time::{Duration, Instant};
    let Ok(path) = std::env::var("VERIN_RUBI_PROBLEMS") else {
        return;
    };
    let problems = std::fs::read_to_string(path).unwrap();
    let seconds = std::env::var("VERIN_RUBI_SECONDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(2);
    let depth = std::env::var("VERIN_RUBI_DEPTH").ok().map(|depth| {
        if depth == "unbounded" {
            None
        } else {
            Some(
                depth
                    .parse()
                    .expect("VERIN_RUBI_DEPTH is an integer or unbounded"),
            )
        }
    });
    let mut solved = [0; 2];
    let mut either = 0;
    let mut only_rubi = 0;
    let mut timeouts = 0;
    let mut errors = 0;
    let mut refuted = 0;
    let mut levels = [
        std::collections::BTreeMap::new(),
        std::collections::BTreeMap::new(),
    ];
    let mut total = 0;
    for line in problems.lines() {
        let mut parts = line.split('\t');
        let (id, symbols, input) = (
            parts.next().unwrap(),
            parts.next().unwrap(),
            parts.next().unwrap(),
        );
        total += 1;
        let new_run = || {
            Run::new(
                Limits {
                    time_limit: Some(Duration::from_secs(seconds)),
                    ..Limits::default()
                },
                Clock::system(),
                CancelToken::new(),
                EngineMemory::new(),
                1,
            )
        };
        let workspace = Workspace::new(crate::engine::registry());
        let settings = std::sync::Arc::new(Settings::default());
        // Keep the historical integration budget: one clock for both methods.
        // Preserve the first answer if the second method hits the limit.
        let (e, x) = workspace.run(settings.clone(), &Run::unlimited(), |ctx| {
            let mut declared = vec![("x", "Reals")];
            declared.extend(symbols.split_whitespace().map(|s| (s, "Reals")));
            declare(ctx, &declared);
            (parse(ctx, input), parse(ctx, "x"))
        });
        let answers = workspace.run(settings.clone(), &new_run(), |ctx| {
            [IntegrateMethod::Rubi, IntegrateMethod::Auto].map(|method| {
                let started = Instant::now();
                let answer = match depth {
                    Some(depth) => verin_integration::rubi_survey::integrate_at_depth(
                        ctx,
                        e,
                        x,
                        if method == IntegrateMethod::Rubi {
                            "rubi"
                        } else {
                            "auto"
                        },
                        depth,
                    ),
                    None => ctx.integrate(
                        e,
                        x,
                        IntegrateOptions {
                            method,
                            ..Default::default()
                        },
                    ),
                }
                .and_then(|value| ctx.force(value));
                let elapsed = started.elapsed();
                answer.and_then(|value| {
                    Ok((
                        value,
                        ctx.is_complete(value, IsCompleteOptions::default())?,
                        elapsed,
                    ))
                })
            })
        });
        let mut done = [false; 2];
        let mut row_timeout = false;
        let mut times = [String::new(), String::new()];
        let mut status = [String::new(), String::new()];
        let mut evidence = ["-".to_string(), "-".to_string()];
        // Both answers, for checks outside the engine.
        let mut printed = [String::new(), String::new()];
        for (i, (method, answer)) in ["rubi", "auto"].into_iter().zip(answers).enumerate() {
            match answer {
                Ok((value, complete, elapsed)) => {
                    status[i] = complete.to_string();
                    done[i] = complete;
                    solved[i] += usize::from(complete);
                    times[i] = format!("{:.1}ms", elapsed.as_secs_f64() * 1e3);
                    printed[i] =
                        workspace.run(settings.clone(), &Run::unlimited(), |ctx| text(ctx, value));
                    if !complete {
                        continue;
                    }
                    // Check independently, not out of the remaining solver time.
                    // The check may use a symbolic derivative from the engine;
                    // that path does not issue a proof.
                    match workspace.run(settings.clone(), &new_run(), |ctx| {
                        let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
                        check(
                            ctx,
                            &[Value::Expr(e), Value::Expr(x), Value::Text(method.into())],
                            &Value::Expr(value),
                        )
                    }) {
                        Ok(level) => {
                            refuted += usize::from(level == EvidenceLevel::Failed);
                            evidence[i] = format!("{level:?}");
                        }
                        Err(error) => {
                            refuted +=
                                usize::from(matches!(error.kind, ErrorKind::ClaimRefuted { .. }));
                            evidence[i] = format!("check error: {:?}", error.kind);
                        }
                    }
                    *levels[i].entry(evidence[i].clone()).or_insert(0) += 1;
                }
                Err(error) => {
                    refuted += usize::from(matches!(error.kind, ErrorKind::ClaimRefuted { .. }));
                    let timeout = matches!(error.kind, ErrorKind::Interrupted { .. });
                    row_timeout |= timeout;
                    errors += usize::from(!timeout);
                    status[i] = if timeout {
                        "timeout".into()
                    } else {
                        format!("error: {:?}", error.kind)
                    };
                }
            }
        }
        either += usize::from(done[0] || done[1]);
        only_rubi += usize::from(done[0] && !done[1]);
        timeouts += usize::from(row_timeout);
        println!(
            "{id}\t{}\t{}\t{}\t{}\t{input}\t{}\t{}\t{}\t{}",
            status[0],
            status[1],
            evidence[0],
            times[0],
            printed[0],
            evidence[1],
            times[1],
            printed[1],
        );
    }
    println!(
        "SUMMARY total {total} rubi_complete {} auto_complete {} only_rubi {only_rubi} either {either} timeouts {timeouts} errors {errors} refuted {refuted} rubi_levels {:?} auto_levels {:?}",
        solved[0], solved[1], levels[0], levels[1],
    );
    assert_eq!(refuted, 0, "an antiderivative failed its derivative check");
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn an_answer_is_guarded_to_the_region_its_theorems_speak_for() {
    // ∫ 1/(x log x) = log|log x| holds for x > 0 only: for x < 0, log(x) is
    // not real and the real rule says nothing (found by Rubi's test problems:
    // without the guard the checker refuted the answer).
    let (answer, level, _) = certified(REAL, "1/(x*log(x))");
    assert_eq!(answer, "log(|log(x)|)  (x > 0, x ≠ 0, log(x) ≠ 0)");
    assert_ne!(level, EvidenceLevel::Failed);
}

/// Uses the same three-column input as coverage_on_rubi_problems. Join
/// on problem id, not row number (timeouts must not shift the sample).
#[test]
#[ignore = "local OSR catalogue and coverage corpus"]
fn survey_on_rubi_problems() {
    let (Ok(file), Ok(path)) = (
        std::env::var("VERIN_RUBI_CATALOGUE"),
        std::env::var("VERIN_RUBI_PROBLEMS"),
    ) else {
        return;
    };
    let data =
        verin_osr::format::ruleset::read_ruleset(&std::fs::read_to_string(file).unwrap()).unwrap();
    let survey = verin_integration::rubi_survey::Survey::new(&data);
    for line in std::fs::read_to_string(path).unwrap().lines() {
        let mut parts = line.split('\t');
        let id = parts.next().unwrap();
        let symbols = parts.next().unwrap();
        let input = parts.next().unwrap();
        with_plain_ctx(|ctx| {
            let mut declared = vec![("x", "Reals")];
            declared.extend(symbols.split_whitespace().map(|s| (s, "Reals")));
            declare(ctx, &declared);
            let e = ctx.parse(input, ParseOptions::default())?;
            let hits = survey.matches(ctx, e, parse(ctx, "x"))?;
            println!("problem\t{id}\t{}", hits.len());
            for (name, fractional) in hits {
                let r = data.rule(name).unwrap();
                println!(
                    "hit\t{id}\t{name}\t{fractional}\t{}",
                    r.is_refuted(verin_osr::Domain::Real)
                );
            }
            Ok(())
        });
    }
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn fractional_primitives_differentiate_on_the_cited_domain() {
    for (symbols, input, guard, proof) in [
        (REAL, "sqrt(x)", "x > 0", "power_real"),
        (
            REAL,
            "(2+3*x)^(-2/3)",
            "3·x + 2 > 0",
            "linearPowerNondeg_real",
        ),
        (REAL, "x^(4/3)*log(x)", "x > 0", "powerLogLinearNondeg_real"),
        (
            &[][..],
            "sqrt(x)",
            "¬(x ∈ NonpositiveReals)",
            "power_complex",
        ),
        (
            &[][..],
            "(2+3*x)^(-2/3)",
            "¬(3·x + 2 ∈ NonpositiveReals)",
            "linearPowerNondeg_complex",
        ),
        (
            &[][..],
            "x^(4/3)*log(x)",
            "¬(x ∈ NonpositiveReals)",
            "Verin.Rules.Rubi.rubi312r5Nondeg_complex",
        ),
    ] {
        let (answer, level, cites) = certified(symbols, input);
        assert!(answer.contains(guard), "{input}: {answer} {cites:?}");
        assert_eq!(
            level,
            EvidenceLevel::NumericallyChecked,
            "{answer} {cites:?}"
        );
        // OSR's proofs under `fractional_powers/1`, except Verin's own
        // complex log recurrence.
        let name = if proof.starts_with("Verin.") {
            assert!(verin_format::theorems::is_known_theorem(proof));
            proof.to_string()
        } else {
            format!("OSR.FractionalPower.{proof}")
        };
        assert!(cites.contains(&name), "{cites:?}");
    }
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn mixed_powers_keep_each_base_and_parameter_case() {
    for (input, proof, guards) in [
        ("x*sqrt(2+x^2)", "rubi1132r3Nondeg_real", &["x ≠ 0"][..]),
        (
            "x^2*(1+x^2)^(-5/2)",
            "rubi1132r6Nondeg_real",
            &["x ≠ 0"][..],
        ),
        (
            "(1+x)^(-1/2)*(1+2*x)^(-3/2)",
            "linLinPow_real",
            &["x + 1 > 0", "2·x + 1 > 0"][..],
        ),
        ("x^a", "power_real", &["a = -1", "log(|x|)", "x > 0"][..]),
    ] {
        let (answer, level, cites) = certified(REAL, input);
        assert!(guards.iter().all(|g| answer.contains(g)), "{answer}");
        assert!(
            matches!(level, EvidenceLevel::NumericallyChecked),
            "{level:?} {answer}"
        );
        assert!(
            cites.contains(&format!("OSR.FractionalPower.{proof}")),
            "{answer} {cites:?}"
        );
    }
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn an_integer_recurrence_does_not_certify_a_fractional_match() {
    // Only p=1 of the complex log recurrence was proved. The p=2
    // instance cannot borrow that citation even though p itself is integral.
    let (answer, _, cites) = certified(&[], "x^(4/3)*log(x)^2");
    assert!(answer.starts_with("integral("), "{answer} {cites:?}");
    assert!(!cites.iter().any(|c| c.starts_with("Verin.Rules.Rubi.")));
}

#[test]
#[ignore = "slow: exercises Rubi chain search on a worker stack"]
fn a_deep_reduction_returns_on_a_worker_stack() {
    on_worker_stack(|| {
        with_plain_ctx(|ctx| {
            declare(ctx, REAL);
            let input = parse(ctx, "(1+b*log(a*x))^60");
            // An unevaluated remainder is allowed; exhausting the worker
            // stack before returning either answer is not.
            verin_integration::rubi_survey::integrate_at_depth(
                ctx,
                input,
                parse(ctx, "x"),
                "rubi",
                Some(64),
            )?;
            Ok(())
        });
    });
}

fn on_worker_stack(body: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(body)
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn polynomial_multipliers_in_a_power_coordinate() {
    for input in [
        "x^4/sqrt(a+b*x)",
        "x^5/(2+3*x^2)^(9/2)",
        "(x^2+1)/(2+3*x)^3",
    ] {
        let (answer, level, cites) = certified(REAL, input);
        assert!(!answer.contains("integral("), "{answer}");
        assert!(
            matches!(
                level,
                EvidenceLevel::NumericallyChecked | EvidenceLevel::VerinProved
            ),
            "{input}: {level:?}"
        );
        if input.contains('b') {
            assert!(
                answer.contains("b = 0") && answer.contains("b·x + a > 0"),
                "{answer}"
            );
            assert!(
                cites.iter().any(|t| t == "OSR.FractionalPower.power_real"),
                "{cites:?}"
            );
        }
    }
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn laurent_expansion_retains_poles_and_constant_phase_branches() {
    for input in [
        "(1/cos(x)-cos(x))^2",
        "(a + b*cosh(a + b*x))^3",
        "1/cos(a+b*x)^6",
    ] {
        let (answer, level, _) = certified(REAL, input);
        assert!(!answer.contains("integral("), "{answer}");
        assert!(
            matches!(
                level,
                EvidenceLevel::NumericallyChecked | EvidenceLevel::VerinProved
            ),
            "{input}: {level:?}"
        );
        if input.contains('b') {
            assert!(answer.contains("b = 0"), "{answer}");
        }
        if input.contains("1/cos(x)") {
            assert!(answer.contains("cos(x) ≠ 0"), "{answer}");
        }
    }
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn neutral_factor_replay_survives_the_coordinate_fallback() {
    // Rubi 1.1.1.3 #1440 has an OSR trace on the neutral-factor pass.
    // The alternative affine expansion has no whole-trace translator.
    with_plain_ctx(|ctx| {
        declare(ctx, REAL);
        let e = parse(ctx, "(1-2*x)^3/(3+5*x)^2");
        let (result, trace) = record(ctx, |ctx| integrate_with(ctx, e, "x", "rubi"));
        let certificate = trace.certificate(ctx, result?)?;
        verin_checking::lean::lean_claim(ctx, &certificate)?;
        Ok(())
    });
}
