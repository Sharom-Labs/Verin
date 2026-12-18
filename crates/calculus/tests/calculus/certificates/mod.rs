//! Exact scalar derivatives and the independent Taylor fallback.

use crate::engine::*;

use crate::support::*;

mod applied;
mod citations;
mod cuts;
mod named;

pub(crate) fn check_derivative(
    ctx: &Ctx<'_>,
    input: &str,
    variable: &str,
    order: i64,
    result: &str,
) -> Result<EvidenceLevel, Error> {
    let result = parse(ctx, result);
    check_derivative_expr(ctx, input, variable, order, result)
}

pub(crate) fn check_derivative_expr(
    ctx: &Ctx<'_>,
    input: &str,
    variable: &str,
    order: i64,
    result: Expr,
) -> Result<EvidenceLevel, Error> {
    let checkers = ctx
        .registry()
        .checkers(ctx.operation("derivative").unwrap());
    assert_eq!(checkers.len(), 1);
    let inputs = [
        Value::Expr(parse(ctx, input)),
        Value::Expr(parse(ctx, variable)),
        Value::Integer(Integer::from_i64(order)),
    ];
    checkers[0](ctx, &inputs, &Value::Expr(result))
}

pub(crate) fn refuted(result: Result<EvidenceLevel, Error>) -> bool {
    matches!(
        result,
        Err(Error {
            kind: ErrorKind::ClaimRefuted { .. },
            ..
        })
    )
}

#[test]
#[ignore = "slow: second derivatives at many points"]
fn computed_derivatives_check() {
    with_ctx(|ctx| {
        for (input, order, expected) in [
            ("x**3*y + 1/(x + y)", 1, EvidenceLevel::CedarProved),
            ("x**3*y + 1/(x + y)", 2, EvidenceLevel::NumericallyChecked),
            ("(x**2 + 1)**(1/2)", 1, EvidenceLevel::NumericallyChecked),
        ] {
            let e = parse(ctx, input);
            let result = derivative_of(ctx, e, "x", order)?;
            let level = check_derivative_expr(ctx, input, "x", order, result)?;
            assert_eq!(level, expected, "{input}");
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: box evaluation of elementary functions"]
fn elementary_derivatives_check_with_boxes() {
    with_ctx(|ctx| {
        assert_eq!(
            check_derivative(ctx, "sin(x)", "x", 1, "cos(x)")?,
            EvidenceLevel::CedarProved
        );
        assert_eq!(
            check_derivative(ctx, "exp(x)*x", "x", 2, "exp(x)*x + 2*exp(x)")?,
            EvidenceLevel::NumericallyChecked
        );
        Ok(())
    });
}

fn proved_first(source: &str, answer: &str) {
    with_ctx(|ctx| {
        assert_eq!(
            check_derivative(ctx, source, "x", 1, answer)?,
            EvidenceLevel::CedarProved,
            "{source}"
        );
        Ok(())
    });
}

#[test]
fn exact_derivatives_compare_euler_modes() {
    proved_first("sin(x)*cos(x)", "cos(2*x)");
    proved_first("exp(x/2)*exp(x/2)", "exp(x)");
}

#[test]
fn nonlinear_wave_derivatives_include_all_chain_factors() {
    proved_first("exp(sin(x*x))", "2*x*cos(x*x)*exp(sin(x*x))");
}

#[test]
fn rational_derivatives_hold_other_symbols_fixed() {
    proved_first("1/(x+y)", "-1/(x+y)**2");
    proved_first("x**3*y", "3*y*x**2");
}

#[test]
fn a_derivative_cannot_exclude_a_regular_point() {
    with_ctx(|ctx| {
        // The cross products agree, but x² has a derivative at zero.
        let missing = ctx.guarded(parse(ctx, "2*x"), &[parse(ctx, "x != 0")])?;
        assert!(refuted(check_derivative_expr(ctx, "x**2", "x", 1, missing)));
        Ok(())
    });
}

#[test]
fn positive_facts_discharge_a_log_slit() {
    with_ctx(|ctx| {
        declare(ctx, &[("t", "PositiveReals")]);
        assert_eq!(
            check_derivative(ctx, "t*log(t)", "t", 1, "1 + log(t)")?,
            EvidenceLevel::CedarProved
        );
        Ok(())
    });
}

#[test]
fn wrong_rules_are_refuted() {
    with_ctx(|ctx| {
        // A wrong power rule, a missing chain factor, a pairwise product
        // rule that forgets a term, and a wrong second derivative.
        let r = check_derivative(ctx, "x**3", "x", 1, "3*x**3");
        assert!(refuted(r.clone()), "{r:?}");
        assert!(refuted(check_derivative(
            ctx,
            "(2*x + 1)**2",
            "x",
            1,
            "2*(2*x + 1)"
        )));
        assert!(refuted(check_derivative(
            ctx,
            "x*y*(x + 1)",
            "x",
            1,
            "y*(x + 1)"
        )));
        assert!(refuted(check_derivative(ctx, "x**4", "x", 2, "4*x**3")));
        Ok(())
    });
}

#[test]
fn wrong_elementary_rules_are_refuted() {
    with_ctx(|ctx| {
        assert!(refuted(check_derivative(ctx, "cos(x)", "x", 1, "sin(x)")));
        assert!(refuted(check_derivative(
            ctx,
            "log(x**2)",
            "x",
            1,
            "1/x**2"
        )));
        Ok(())
    });
}

#[test]
fn guarded_results_check_where_defined() {
    with_ctx(|ctx| {
        let e = parse(ctx, "x**2*y/y + log(z)");
        let result = derivative_of(ctx, e, "x", 1)?;
        assert_eq!(text(ctx, result), "2·x  (y ≠ 0, z ≠ 0)");
        let level = check_derivative_expr(ctx, "x**2*y/y + log(z)", "x", 1, result)?;
        assert_eq!(level, EvidenceLevel::NumericallyChecked);
        Ok(())
    });
}

#[test]
#[ignore = "slow: Taylor fallback for a second derivative"]
fn recorded_certificates_check() {
    with_ctx(|ctx| {
        let f = matrix(ctx, &[&["x*sin(y)"], &["x**2 + y"]]);
        let (result, recording) = cedar_checking::record(ctx, |ctx| jacobian(ctx, f, &["x", "y"]));
        result?;
        let e = parse(ctx, "exp(x**2)");
        let (result, second) = cedar_checking::record(ctx, |ctx| derivative_of(ctx, e, "x", 2));
        result?;
        let steps = [recording.steps(), second.steps()].concat();
        let mut checked = 0;
        for step in steps {
            if let cedar_checking::RecordedStep::Operation(step) = step
                && let Some(certificate) = &step.certificate
            {
                let level = cedar_checking::check_certificate(ctx, certificate)?;
                let expected =
                    if Some(certificate.kind) == ctx.registry().certificate_kind("jacobian") {
                        EvidenceLevel::CedarProved
                    } else {
                        EvidenceLevel::NumericallyChecked
                    };
                assert_eq!(level, expected);
                checked += 1;
            }
        }
        assert_eq!(checked, 2);
        Ok(())
    });
}

#[test]
fn a_wrong_jacobian_entry_is_refuted() {
    with_ctx(|ctx| {
        let checkers = ctx.registry().checkers(ctx.operation("jacobian").unwrap());
        let f = matrix(ctx, &[&["x*y"], &["x + y"]]);
        let variables = Value::List(vec![
            Value::Expr(parse(ctx, "x")),
            Value::Expr(parse(ctx, "y")),
        ]);
        let inputs = [Value::Expr(f), variables];
        let right = matrix(ctx, &[&["y", "x"], &["1", "1"]]);
        assert_eq!(
            checkers[0](ctx, &inputs, &Value::Expr(right))?,
            EvidenceLevel::CedarProved
        );
        let wrong = matrix(ctx, &[&["y", "y"], &["1", "1"]]);
        assert!(refuted(checkers[0](ctx, &inputs, &Value::Expr(wrong))));
        Ok(())
    });
}

#[test]
fn certificates_cite_the_rules_used_across_terms_and_columns() {
    with_ctx(|ctx| {
        let f = parse(ctx, "sin(x)*x**x + arcsin(x)");
        let (value, derivative) = cedar_checking::record(ctx, |ctx| derivative_of(ctx, f, "x", 1));
        value?;
        let vector = matrix(ctx, &[&["exp(x)", "tanh(y)"]]);
        let (value, jac) = cedar_checking::record(ctx, |ctx| jacobian(ctx, vector, &["x", "y"]));
        value?;
        for (steps, rules) in [
            (
                derivative.steps(),
                &["Sum", "Product", "Sin", "PowerSlitPlane", "ArcsinOffCut"][..],
            ),
            (jac.steps(), &["Exp", "Tanh"][..]),
        ] {
            let certificate = steps
                .iter()
                .find_map(|step| match step {
                    cedar_checking::RecordedStep::Operation(op) => op.certificate.as_ref(),
                    _ => None,
                })
                .unwrap();
            for cite in &certificate.cites {
                assert!(cedar_format::theorems::is_known_theorem(&cite.0));
            }
            for rule in rules {
                let name = format!("Cedar.Rules.derivative{rule}");
                assert_eq!(
                    certificate.cites.iter().filter(|t| t.0 == name).count(),
                    1,
                    "{name}"
                );
            }
        }
        Ok(())
    });
}

#[test]
fn matrix_derivative_checks_every_entry_and_the_rectangular_shape() {
    with_ctx(|ctx| {
        let f = matrix(ctx, &[&["x*y", "x^2", "x"], &["y", "x^3", "x*y^2"]]);
        let d = derivative_of(ctx, f, "x", 1)?;
        let checker = ctx
            .registry()
            .checkers(ctx.operation("derivative").unwrap())[0];
        let inputs = [
            Value::Expr(f),
            Value::Expr(parse(ctx, "x")),
            Value::Integer(Integer::ONE),
        ];
        let level = |v| checker(ctx, &inputs, &Value::Expr(v));
        assert_eq!(level(d)?, EvidenceLevel::CedarProved);
        let wrong = matrix(ctx, &[&["y", "2*x", "1"], &["0", "3*x^2", "y"]]);
        assert!(refuted(level(wrong)));
        let transposed = matrix(ctx, &[&["y", "0"], &["2*x", "3*x^2"], &["1", "y^2"]]);
        assert_eq!(level(transposed)?, EvidenceLevel::Failed);
        Ok(())
    });
}

#[test]
fn jacobian_uses_the_requested_column_order_for_a_row_vector() {
    with_ctx(|ctx| {
        let f = matrix(ctx, &[&["x*y", "x^2+y", "x"]]);
        let vars = Value::List(vec![
            Value::Expr(parse(ctx, "y")),
            Value::Expr(parse(ctx, "x")),
        ]);
        let checker = ctx.registry().checkers(ctx.operation("jacobian").unwrap())[0];
        let inputs = [Value::Expr(f), vars];
        let level = |v| checker(ctx, &inputs, &Value::Expr(v));
        let right = jacobian(ctx, f, &["y", "x"])?;
        assert_eq!(level(right)?, EvidenceLevel::CedarProved);
        let swapped = jacobian(ctx, f, &["x", "y"])?;
        assert!(refuted(level(swapped)));
        let short = matrix(ctx, &[&["x", "y"], &["1", "2*x"]]);
        assert_eq!(level(short)?, EvidenceLevel::Failed);
        Ok(())
    });
}

#[test]
#[ignore = "slow: Taylor evaluation of a guarded logarithm"]
fn a_single_logarithm_does_not_silently_discharge_a_jacobian_cut() {
    with_ctx(|ctx| {
        let f = matrix(ctx, &[&["x", "x+log(y)"]]);
        let vars = Value::List(vec![Value::Expr(parse(ctx, "x"))]);
        let checker = ctx.registry().checkers(ctx.operation("jacobian").unwrap())[0];
        let result = jacobian(ctx, f, &["x"])?;
        assert_eq!(
            checker(ctx, &[Value::Expr(f), vars], &Value::Expr(result))?,
            EvidenceLevel::NumericallyChecked
        );
        Ok(())
    });
}
