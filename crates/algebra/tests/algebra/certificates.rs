//! Results pass the checkers `verin-checking` registers, and recorded
//! certificates check exactly.

use verin_checking::{RecordedStep, Recording, check_certificate, record};
use verin_kernel::*;

use crate::support::*;

fn checked(
    ctx: &Ctx<'_>,
    operation: &str,
    inputs: &[Expr],
    output: Expr,
) -> Result<EvidenceLevel, Error> {
    let id = ctx.operation(operation).unwrap();
    let inputs: Vec<Value> = inputs.iter().map(|&e| Value::Expr(e)).collect();
    let checker = ctx.registry().checkers(id)[0];
    checker(ctx, &inputs, &Value::Expr(output))
}

/// `operation(input)` passes its registered checker at `VerinProved`.
fn assert_proved(operation: &str, input: &str) {
    with_checked_ctx(|ctx| {
        let e = parse(ctx, input);
        let Value::Expr(result) = ctx.call_named(operation, &[Value::Expr(e)])? else {
            panic!("{operation} returned something other than an expression");
        };
        assert_eq!(
            checked(ctx, operation, &[e], result)?,
            EvidenceLevel::VerinProved,
            "{operation}({input})"
        );
        Ok(())
    });
}

#[test]
fn expansions_are_proved_exactly() {
    assert_proved("expand", "(x+y+1)**3");
}

#[test]
fn factorizations_are_proved_exactly() {
    assert_proved("factor", "x**4-1");
}

#[test]
fn reciprocal_quartic_structure_requires_all_three_quadratic_checks() {
    with_checked_ctx(|ctx| {
        for (input, expected) in [
            ("x**4 - 10*x**2 + 1", EvidenceLevel::VerinProved),
            // Factors as (x² + x - 1)(x² - x - 1), despite being rootless.
            ("x**4 - 3*x**2 + 1", EvidenceLevel::Inconclusive),
        ] {
            let e = parse(ctx, input);
            assert_eq!(checked(ctx, "factor", &[e], e)?, expected);
        }
        Ok(())
    });
}

#[test]
fn cancellations_are_proved_exactly_with_their_guards() {
    assert_proved("cancel", "(x**2-1)/(x-1)");
}

#[test]
fn cancellations_of_inverted_denominators_are_proved_exactly() {
    assert_proved("cancel", "1/(1/(x+1)+1)");
}

#[test]
fn identities_in_function_atoms_do_not_certify_factorization_or_lowest_terms() {
    with_checked_ctx(|ctx| {
        for (operation, input) in [
            ("factor", "sin(x)**2 - 1"),
            ("cancel", "(sin(x)**2 - 1)/(sin(x)**2 - 2*sin(x) + 1)"),
        ] {
            let e = parse(ctx, input);
            let Value::Expr(result) = ctx.call_named(operation, &[Value::Expr(e)])? else {
                panic!("{operation} did not return an expression");
            };
            assert_eq!(
                checked(ctx, operation, &[e], result)?,
                EvidenceLevel::Inconclusive,
                "{operation}({input})"
            );
        }
        Ok(())
    });
    // A cancellation with a constant denominator needs no coprimality
    // test over function atoms.
    assert_proved("cancel", "(sin(x)**2 - 1)/(sin(x) - 1)");
}

#[test]
fn an_expanded_repeated_multivariate_factor_is_not_a_certified_factorization() {
    with_checked_ctx(|ctx| {
        for (input, answer) in [
            ("(x*y + 1)**2", "x**2*y**2 + 2*x*y + 1"),
            // Each displayed base is square-free, but both contain y + 1.
            ("(x+1)*(x+2)*(y+1)**2", "(x*y+x+y+1)*(x*y+x+2*y+2)"),
        ] {
            let input = parse(ctx, input);
            let answer = parse(ctx, answer);
            assert_eq!(
                checked(ctx, "factor", &[input], answer)?,
                EvidenceLevel::Inconclusive
            );
        }
        Ok(())
    });
}

#[test]
fn an_explicit_multivariate_factor_multiplicity_can_be_proved() {
    assert_proved("factor", "x**2*y**2 + 2*x*y + 1");
}

#[test]
fn common_denominators_are_proved_exactly() {
    assert_proved("together", "1/x+1/y");
}

#[test]
fn a_dropped_guard_is_not_proved() {
    with_checked_ctx(|ctx| {
        let e = parse(ctx, "(x**2-1)/(x-1)");
        let wrong = parse(ctx, "x+1");
        assert_ne!(
            checked(ctx, "cancel", &[e], wrong)?,
            EvidenceLevel::VerinProved
        );
        Ok(())
    });
}

#[test]
fn a_wrong_expansion_is_refuted() {
    with_checked_ctx(|ctx| {
        let e = parse(ctx, "(x+1)**2");
        let wrong = parse(ctx, "x**2+1");
        assert!(matches!(
            checked(ctx, "expand", &[e], wrong),
            Err(Error {
                kind: ErrorKind::ClaimRefuted { .. },
                ..
            })
        ));
        Ok(())
    });
}

#[test]
fn gcds_are_proved_and_wrong_ones_refuted() {
    with_checked_ctx(|ctx| {
        let (a, b) = (parse(ctx, "x**2-1"), parse(ctx, "x**2+2*x+1"));
        let g = gcd(ctx, a, b)?;
        assert_eq!(checked(ctx, "gcd", &[a, b], g)?, EvidenceLevel::VerinProved);
        let one = parse(ctx, "1");
        assert!(checked(ctx, "gcd", &[a, b], one).is_err());
        let (c, d) = (parse(ctx, "x**2*y+x*y"), parse(ctx, "x*y**2+y**2"));
        // Several variables: coprime cofactors by specialization.
        let h = gcd(ctx, c, d)?;
        assert_eq!(checked(ctx, "gcd", &[c, d], h)?, EvidenceLevel::VerinProved);
        Ok(())
    });
}

fn recorded_level(ctx: &Ctx<'_>, recording: &Recording) -> Result<EvidenceLevel, Error> {
    let certificates: Vec<Certificate> = recording
        .steps()
        .into_iter()
        .filter_map(|step| match step {
            RecordedStep::Operation(step) => step.certificate,
            RecordedStep::Construction(_) => None,
        })
        .collect();
    assert_eq!(certificates.len(), 1);
    check_certificate(ctx, &certificates[0])
}

/// Records `body`, then checks its one certificate exactly.
fn assert_certificate_proved(body: impl FnOnce(&Ctx<'_>) -> Result<Expr, Error>) {
    with_checked_ctx(|ctx| {
        let (result, recording) = record(ctx, body);
        result?;
        assert_eq!(recorded_level(ctx, &recording)?, EvidenceLevel::VerinProved);
        Ok(())
    });
}

#[test]
fn a_recorded_gcd_carries_bezout_coefficients_that_check() {
    assert_certificate_proved(|ctx| {
        let (a, b) = (parse(ctx, "x**3-x"), parse(ctx, "x**2+x"));
        gcd(ctx, a, b)
    });
}

#[test]
fn a_recorded_factorization_multiplies_back() {
    assert_certificate_proved(|ctx| factor(ctx, parse(ctx, "x**2-4")));
}

#[test]
fn a_recorded_cancellation_preserves_values_and_poles() {
    assert_certificate_proved(|ctx| cancel(ctx, parse(ctx, "(x**2-1)/(x**2+2*x+1)")));
}

/// Calls `operation` on parsed arguments (a `[...]` text is a list) and
/// returns the arguments and the result.
fn call(ctx: &Ctx<'_>, operation: &str, arguments: &[&str]) -> (Vec<Value>, Value) {
    let values: Vec<Value> = arguments
        .iter()
        .map(|&text| match text.strip_prefix('[') {
            Some(list) => Value::List(
                list.trim_end_matches(']')
                    .split(',')
                    .map(|item| Value::Expr(parse(ctx, item)))
                    .collect(),
            ),
            None => Value::Expr(parse(ctx, text)),
        })
        .collect();
    let output = ctx.call_named(operation, &values).unwrap();
    (values, output)
}

fn level(
    ctx: &Ctx<'_>,
    operation: &str,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let checker = ctx.registry().checkers(ctx.operation(operation).unwrap())[0];
    checker(ctx, inputs, output)
}

/// The operation and its recorded certificate both report `expected`.
fn assert_checked(operation: &str, arguments: &[&str], expected: EvidenceLevel) {
    with_checked_ctx(|ctx| {
        let ((inputs, output), recording) = record(ctx, |ctx| call(ctx, operation, arguments));
        assert_eq!(
            level(ctx, operation, &inputs, &output)?,
            expected,
            "{operation}{arguments:?}"
        );
        assert_eq!(recorded_level(ctx, &recording)?, expected);
        Ok(())
    });
}

#[test]
fn pseudo_remainders_are_proved() {
    assert_checked(
        "pseudo_remainder",
        &["x*y**2 + 1", "2*y + x", "y"],
        EvidenceLevel::VerinProved,
    );
    assert_checked(
        "pseudo_remainder",
        &["x + y", "x**2", "x"],
        EvidenceLevel::VerinProved,
    );
}

#[test]
fn symbolic_resultants_are_proved() {
    assert_checked(
        "resultant",
        &["x**2*y + 1", "x**2 + y", "x"],
        EvidenceLevel::VerinProved,
    );
}

#[test]
fn gaussian_resultants_are_proved() {
    assert_checked(
        "resultant",
        &["x**2 - 2", "x - I", "x"],
        EvidenceLevel::VerinProved,
    );
}

#[test]
fn symbolic_discriminants_are_proved() {
    assert_checked(
        "discriminant",
        &["a*x**2 + b*x + c", "x"],
        EvidenceLevel::VerinProved,
    );
}

#[test]
fn symbolic_subresultant_sequences_are_proved() {
    assert_checked(
        "subresultants",
        &["x**2 + y", "x + 1", "x"],
        EvidenceLevel::VerinProved,
    );
}

#[test]
fn degrees_are_proved() {
    assert_checked(
        "degree",
        &["x**2*y + y**3*z", "[x,y]"],
        EvidenceLevel::VerinProved,
    );
}

#[test]
fn gaussian_gcds_are_proved() {
    assert_checked("gcd", &["x**2 + 1", "x - I"], EvidenceLevel::VerinProved);
}

fn refuted_at_a_point(result: Result<EvidenceLevel, Error>) -> bool {
    matches!(
        result,
        Err(Error {
            kind: ErrorKind::ClaimRefuted {
                counterexample: Some(_),
                ..
            },
            ..
        })
    )
}

#[test]
fn an_off_by_sign_resultant_is_refuted_with_a_counterexample() {
    with_checked_ctx(|ctx| {
        let (inputs, output) = call(ctx, "resultant", &["x**2*y + 1", "x + y", "x"]);
        let Value::Expr(result) = output else {
            unreachable!()
        };
        let negated = Value::Expr(ctx.multiply(parse(ctx, "-1"), result)?);
        assert!(refuted_at_a_point(level(
            ctx,
            "resultant",
            &inputs,
            &negated
        )));
        Ok(())
    });
}

#[test]
fn a_wrong_pseudo_remainder_is_refuted_with_a_counterexample() {
    with_checked_ctx(|ctx| {
        let (inputs, _) = call(ctx, "pseudo_remainder", &["x*y**2 + 1", "2*y + x", "y"]);
        let wrong = Value::Expr(parse(ctx, "x**3 + 3"));
        assert!(refuted_at_a_point(level(
            ctx,
            "pseudo_remainder",
            &inputs,
            &wrong
        )));
        Ok(())
    });
}

#[test]
fn a_wrong_subresultant_is_refuted_with_a_counterexample() {
    with_checked_ctx(|ctx| {
        let (inputs, output) = call(ctx, "subresultants", &["x**2 + y", "x + 1", "x"]);
        let Value::List(mut items) = output else {
            unreachable!()
        };
        let Some(Value::Expr(last)) = items.pop() else {
            unreachable!()
        };
        items.push(Value::Expr(ctx.add(last, parse(ctx, "y"))?));
        let wrong = Value::List(items);
        assert!(refuted_at_a_point(level(
            ctx,
            "subresultants",
            &inputs,
            &wrong
        )));
        Ok(())
    });
}

#[test]
fn results_keeping_their_inputs_guards_are_checked() {
    with_checked_ctx(|ctx| {
        let guarded = cancel(ctx, parse(ctx, "(x**2 - 1)/(x - 1)"))?;
        for other in ["x**2 + 2", "x**2 + y"] {
            let inputs = [
                Value::Expr(guarded),
                Value::Expr(parse(ctx, other)),
                Value::Expr(parse(ctx, "x")),
            ];
            for operation in ["subresultants", "resultant", "pseudo_remainder"] {
                let output = ctx.call_named(operation, &inputs)?;
                assert_eq!(
                    level(ctx, operation, &inputs, &output)?,
                    EvidenceLevel::VerinProved,
                    "{operation}"
                );
            }
        }
        Ok(())
    });
}

/// The condition of a part that cancels is neither refuted nor ignored.
#[test]
fn a_result_without_the_domain_of_a_cancelled_part_is_not_proved() {
    with_checked_ctx(|ctx| {
        let cancelling = "((log(y) + 1)**2 - log(y)**2 - 2*log(y))*x";
        for (operation, other) in [
            ("subresultants", "0"),
            ("subresultants", "x + 1"),
            ("pseudo_remainder", "x + 1"),
        ] {
            let inputs = [cancelling, other, "x"].map(|e| Value::Expr(parse(ctx, e)));
            let output = ctx.call_named(operation, &inputs)?;
            // Without the conditions.
            let value = |v: &Value| match v {
                Value::Expr(e) => Value::Expr(match ctx.view(*e).unwrap() {
                    NodeView::Guarded { value, .. } => value,
                    _ => *e,
                }),
                _ => panic!("{v:?}"),
            };
            let bare = match &output {
                Value::List(items) => Value::List(items.iter().map(value).collect()),
                one => value(one),
            };
            assert_ne!(output, bare, "{operation}: no condition");
            assert_ne!(
                level(ctx, operation, &inputs, &output)?,
                EvidenceLevel::Failed
            );
            let claimed = level(ctx, operation, &inputs, &bare);
            assert!(
                !matches!(claimed, Ok(EvidenceLevel::VerinProved)),
                "{operation} with {other}: {claimed:?}"
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: four checked operations on a dozen pairs, defective and Gaussian ones included"]
fn varied_eliminants_are_checked() {
    use EvidenceLevel::VerinProved as Exact;
    let pairs = [
        (
            "x**4 + x**3 - y*x + 1",
            "2*x**3 + y*x**2 - 1",
            Exact,
            Some(Exact),
        ),
        ("x**2 + y", "x**5 + 2", Exact, Some(Exact)),
        ("x**6 + x**4 - 2*x + 1", "x**3 - 1", Exact, Some(Exact)),
        (
            "(x - 1)**2*(x + y)",
            "(x - 1)*(x**2 + 3)",
            Exact,
            Some(Exact),
        ),
        ("x**3 + I*x + 1", "x**2 - I", Exact, Some(Exact)),
        ("3*x**2/2 + y/3", "x/5 - 1", Exact, Some(Exact)),
        ("y*x**3 + x", "y*x**2 + 1", Exact, Some(Exact)),
        (
            "x**8 + x**6 - 3*x**4 - 3*x**3 + 8*x**2 + 2*x - 5",
            "3*x**6 + 5*x**4 - 4*x**2 - 9*x + 21",
            Exact,
            Some(Exact),
        ),
        ("x**2 + 1", "7", Exact, Some(Exact)),
        ("5", "x**2 + 1", Exact, None),
        ("x**2*z + y", "z*x + y**2", Exact, Some(Exact)),
    ];
    with_checked_ctx(|ctx| {
        for (a, b, sylvester, discriminant) in pairs {
            for (operation, expected) in [
                ("resultant", sylvester),
                ("subresultants", sylvester),
                ("pseudo_remainder", Exact),
            ] {
                let (inputs, output) = call(ctx, operation, &[a, b, "x"]);
                let found = level(ctx, operation, &inputs, &output)?;
                assert_eq!(found, expected, "{operation}({a}, {b})");
            }
            if let Some(expected) = discriminant {
                let (inputs, output) = call(ctx, "discriminant", &[a, "x"]);
                let found = level(ctx, "discriminant", &inputs, &output)?;
                assert_eq!(found, expected, "discriminant({a})");
            }
        }
        Ok(())
    });
}

#[test]
fn a_gcd_certificate_does_not_certify_a_wrong_cancellation() {
    with_checked_ctx(|ctx| {
        let input = parse(ctx, "(x**2 - 1)/(x - 1)");
        let (common, gcd_recording) =
            record(ctx, |ctx| gcd(ctx, parse(ctx, "x**2-1"), parse(ctx, "x-1")));
        let gcd_certificate = gcd_recording.certificate(ctx, common?)?;
        let positive = parse(ctx, "x > 1");
        let ordinary = parse(ctx, "x+1");
        for output in [
            parse(ctx, "x+2"),
            ordinary,
            ctx.guarded(ordinary, &[positive])?,
        ] {
            let (_, recording) = record(ctx, |ctx| {
                ctx.record(|| Step {
                    operation: ctx.operation("cancel").unwrap(),
                    inputs: vec![Value::Expr(input)],
                    output: Value::Expr(output),
                    rule: None,
                    certificate: Some(gcd_certificate.clone()),
                });
            });
            let error = recording.certify(ctx, output).unwrap_err();
            assert!(
                matches!(error.kind, ErrorKind::ClaimRefuted { .. }),
                "{error:?}"
            );
        }
        Ok(())
    });
}
