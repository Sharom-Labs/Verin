//! The `taylor_at_points` checker on the named elementary functions: their
//! derivatives are confirmed at sample points (off their branch cuts, or
//! on them along a real path) and wrong rules refuted.

use crate::engine::*;

use super::{check_derivative, check_derivative_expr, refuted};
use crate::support::*;

fn call(ctx: &Ctx<'_>, name: &str, arguments: &[Expr]) -> Expr {
    let function = ctx.registry().function(name).unwrap();
    ctx.construct(function, arguments).unwrap()
}

/// A symbol declared real.
fn real(ctx: &Ctx<'_>, name: &str) -> Expr {
    let options = SymbolOptions {
        domain: Some(call(ctx, "Reals", &[])),
        ..SymbolOptions::default()
    };
    ctx.symbol(name, options).unwrap()
}

/// Checks `d^order input / d variable^order = result`.
fn check(
    ctx: &Ctx<'_>,
    input: Expr,
    variable: Expr,
    order: i64,
    result: Expr,
) -> Result<EvidenceLevel, Error> {
    let checkers = ctx
        .registry()
        .checkers(ctx.operation("derivative").unwrap());
    let inputs = [
        Value::Expr(input),
        Value::Expr(variable),
        Value::Integer(Integer::from_i64(order)),
    ];
    checkers[0](ctx, &inputs, &Value::Expr(result))
}

/// The computed derivative of each input, confirmed by the checker.
fn computed_derivatives_check(inputs: &[&str]) {
    with_ctx(|ctx| {
        for input in inputs {
            let e = parse(ctx, input);
            let result = derivative_of(ctx, e, "x", 1)?;
            let level = check_derivative_expr(ctx, input, "x", 1, result)?;
            assert_eq!(level, EvidenceLevel::NumericallyChecked, "{input}");
        }
        Ok(())
    });
}

// Only the derivative's coefficients are needed, never the function's
// value, so none of these needs a named function's enclosure; these are
// exact at every point.
#[test]
fn the_arctan_rule_checks() {
    computed_derivatives_check(&["arctan(3*x + 1)"]);
}

#[test]
fn the_artanh_rule_checks() {
    computed_derivatives_check(&["artanh(x)"]);
}

#[test]
#[ignore = "slow: roots need boxes at most points"]
fn root_rules_check() {
    computed_derivatives_check(&["arcsin(x)", "arccos(x)", "arsinh(x)", "arcosh(x)"]);
}

#[test]
#[ignore = "slow: chain factors at points needing boxes"]
fn chain_factors_check() {
    computed_derivatives_check(&[
        "arcsin(x**2)",
        "arccos(2*x + 1)",
        "arctan(3*x + 1)",
        "arsinh(1/x)",
        "arcosh(2*x)",
        "artanh(x/2)",
        "arctan(x=x + 1, y=x**2)",
        "arctan(x=x, y=3)",
    ]);
}

/// The derivative of `arctan(x=x, y=y)` for real `y` and `x` in one of them.
fn arctan2_rule_checks(first: bool) {
    with_ctx(|ctx| {
        let (x, y) = (real(ctx, "x"), real(ctx, "y"));
        let e = call(ctx, "arctan_xy", &[x, y]);
        let variable = if first { y } else { x };
        let result = ctx.force(ctx.derivative(e, variable, DerivativeOptions::default())?)?;
        let level = check(ctx, e, variable, 1, result)?;
        assert_eq!(level, EvidenceLevel::NumericallyChecked);
        Ok(())
    });
}

#[test]
fn the_arctan2_rule_checks_in_y() {
    arctan2_rule_checks(true);
}

#[test]
fn the_arctan2_rule_checks_in_x() {
    arctan2_rule_checks(false);
}

/// The rules against the principal values' defining formulas (`I` is the
/// imaginary unit), whose derivatives the checker computes from `log` and
/// roots alone: on the cuts too, where both sides give the one-sided
/// derivative from the side the principal value is continuous with.
#[test]
#[ignore = "slow: the defining formulas need boxes at most points"]
fn rules_agree_with_the_defining_formulas() {
    with_ctx(|ctx| {
        for (definition, rule) in [
            ("-I*log(I*x + sqrt(1 - x**2))", "(1 - x**2)**(-1/2)"),
            ("(log(1 + I*x) - log(1 - I*x))/(2*I)", "1/(1 + x**2)"),
            ("log(x + sqrt(1 + x**2))", "(1 + x**2)**(-1/2)"),
            (
                "log(x + sqrt(x + 1)*sqrt(x - 1))",
                "(x + 1)**(-1/2)*(x - 1)**(-1/2)",
            ),
            ("(log(1 + x) - log(1 - x))/2", "1/(1 - x**2)"),
        ] {
            assert_eq!(
                check_derivative(ctx, definition, "x", 1, rule)?,
                EvidenceLevel::NumericallyChecked,
                "{definition}"
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: roots need boxes at most points"]
fn arcosh_checks_along_the_reals() {
    with_ctx(|ctx| {
        // Through the cut x < 1, where the claim is the one-sided
        // derivative from above.
        let x = real(ctx, "x");
        let input = call(ctx, "arcosh", &[x]);
        let result = ctx.force(ctx.derivative(input, x, DerivativeOptions::default())?)?;
        assert_eq!(
            check(ctx, input, x, 1, result)?,
            EvidenceLevel::NumericallyChecked
        );
        Ok(())
    });
}

#[test]
fn wrong_rational_rules_are_refuted() {
    wrong_rules_are_refuted(&[
        ("artanh(x)", "1/(1 + x**2)"),
        ("arctan(x)", "1/(1 - x**2)"),
        // A missing chain factor.
        ("arctan(3*x)", "1/(1 + 9*x**2)"),
    ]);
}

#[test]
#[ignore = "slow: roots need boxes at most points"]
fn wrong_root_rules_are_refuted() {
    wrong_rules_are_refuted(&[
        // A missing chain factor.
        ("arcsin(x**2)", "(1 - x**4)**(-1/2)"),
        // A wrong sign.
        ("arccos(x)", "(1 - x**2)**(-1/2)"),
        ("arsinh(x)", "(x**2 - 1)**(-1/2)"),
        // One root: the wrong sign where Re x < 0.
        ("arcosh(x)", "(x**2 - 1)**(-1/2)"),
    ]);
}

fn wrong_rules_are_refuted(claims: &[(&str, &str)]) {
    with_ctx(|ctx| {
        for (input, wrong) in claims {
            assert!(
                refuted(check_derivative(ctx, input, "x", 1, wrong)),
                "{input}"
            );
        }
        Ok(())
    });
}

#[test]
fn a_wrong_arctan2_rule_is_refuted() {
    with_ctx(|ctx| {
        let (x, y) = (real(ctx, "x"), real(ctx, "y"));
        let e = call(ctx, "arctan_xy", &[x, y]);
        // The sign of ∂/∂x flipped.
        let wrong = parse(ctx, "y/(x**2 + y**2)");
        let wrong = ctx.force(ctx.replace_matching(
            wrong,
            &[
                ctx.rule(parse(ctx, "x"), x, RuleOptions::default())?,
                ctx.rule(parse(ctx, "y"), y, RuleOptions::default())?,
            ],
            ReplaceMatchingOptions::default(),
        )?)?;
        assert!(refuted(check(ctx, e, x, 1, wrong)));
        Ok(())
    });
}

#[test]
#[ignore = "slow: exp boxes at every point"]
fn hyperbolic_rules_check_against_exp() {
    with_ctx(|ctx| {
        for (input, result) in [
            ("sinh(x)", "(exp(x) + exp(-x))/2"),
            ("cosh(x)", "(exp(x) - exp(-x))/2"),
            ("tanh(x)", "4/(exp(x) + exp(-x))**2"),
            ("sinh(x**2)", "x*(exp(x**2) + exp(-x**2))"),
        ] {
            assert_eq!(
                check_derivative(ctx, input, "x", 1, result)?,
                EvidenceLevel::NumericallyChecked,
                "{input}"
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: exp boxes at every point"]
fn wrong_hyperbolic_rules_are_refuted() {
    with_ctx(|ctx| {
        for (input, wrong) in [
            // tanh′ = 1 + tanh², written with exp.
            ("tanh(x)", "1 + ((exp(x) - exp(-x))/(exp(x) + exp(-x)))**2"),
            // cosh′ = -sinh, as for cos.
            ("cosh(x)", "-(exp(x) - exp(-x))/2"),
            // A missing chain factor.
            ("sinh(x**2)", "(exp(x**2) + exp(-x**2))/2"),
        ] {
            assert!(
                refuted(check_derivative(ctx, input, "x", 1, wrong)),
                "{input}"
            );
        }
        Ok(())
    });
}

#[test]
fn dropped_terms_check_where_defined() {
    with_ctx(|ctx| {
        for input in ["x + arctan(y)", "x + artanh(y)"] {
            let e = parse(ctx, input);
            let result = derivative_of(ctx, e, "x", 1)?;
            let level = check_derivative_expr(ctx, input, "x", 1, result)?;
            assert_eq!(level, EvidenceLevel::NumericallyChecked, "{input}");
        }
        Ok(())
    });
}

#[test]
fn a_guard_too_strict_is_refuted() {
    with_ctx(|ctx| {
        // arctan(y) is defined off the reals too.
        let y = parse(ctx, "y");
        let reals = call(ctx, "Reals", &[]);
        let member = ctx.construct_builtin(BuiltinFunction::Element, &[y, reals])?;
        let strict = ctx.guarded(parse(ctx, "1"), &[member])?;
        let input = parse(ctx, "x + arctan(y)");
        assert!(refuted(check(ctx, input, parse(ctx, "x"), 1, strict)));
        Ok(())
    });
}

#[test]
#[ignore = "slow: exp boxes at every point"]
fn hyperbolic_rules_check() {
    computed_derivatives_check(&[
        "sinh(x)",
        "cosh(x)",
        "tanh(x)",
        "cosh(x**2)",
        "tanh(2*x + 1)",
    ]);
    with_ctx(|ctx| {
        let e = parse(ctx, "tanh(x)");
        let result = derivative_of(ctx, e, "x", 2)?;
        let level = check_derivative_expr(ctx, "tanh(x)", "x", 2, result)?;
        assert_eq!(level, EvidenceLevel::NumericallyChecked);
        Ok(())
    });
}

#[test]
#[ignore = "slow: named-function values need boxes at most points"]
fn compositions_check() {
    // Each needs a named function's value: as a factor, inside another
    // function, or in the claimed result.
    computed_derivatives_check(&[
        "x*arctan(x)",
        "exp(arcsin(x))",
        "arsinh(x)**2",
        "sin(arctan(x=2, y=x))",
        "arctan(sinh(x))",
        "tanh(arcosh(x))",
    ]);
}

#[test]
fn the_second_derivative_of_arctan_checks() {
    second_derivatives(&["arctan(x)"]);
}

#[test]
fn the_second_derivative_of_artanh_checks() {
    second_derivatives(&["artanh(x)"]);
}

#[test]
#[ignore = "slow: roots need boxes at most points"]
fn second_derivatives_of_roots_check() {
    second_derivatives(&["arcsin(x)", "arcosh(x)"]);
}

fn second_derivatives(inputs: &[&str]) {
    with_ctx(|ctx| {
        for input in inputs {
            let e = parse(ctx, input);
            let result = derivative_of(ctx, e, "x", 2)?;
            let level = check_derivative_expr(ctx, input, "x", 2, result)?;
            assert_eq!(level, EvidenceLevel::NumericallyChecked, "{input}");
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: exp boxes at every point"]
fn wrong_hyperbolic_rules_in_named_form_are_refuted() {
    with_ctx(|ctx| {
        for (input, wrong) in [
            ("tanh(x)", "1 + tanh(x)**2"),
            ("cosh(x)", "-sinh(x)"),
            ("sinh(x**2)", "cosh(x**2)"),
        ] {
            assert!(
                refuted(check_derivative(ctx, input, "x", 1, wrong)),
                "{input}"
            );
        }
        Ok(())
    });
}

/// Each incomplete elliptic integral of a real amplitude with its
/// integrand, whose numbers are `m = 1/2` and `n = -2/3`.
fn elliptic_integrals(ctx: &Ctx<'_>) -> Vec<(Expr, &'static str)> {
    let x = real(ctx, "x");
    let (m, n) = (parse(ctx, "1/2"), parse(ctx, "-2/3"));
    let of = |name, arguments: &[Expr]| call(ctx, name, arguments);
    vec![
        (
            of("elliptic_integral_first_kind", &[x, m]),
            "1/sqrt(1 - sin(x)^2/2)",
        ),
        (
            of("elliptic_integral_second_kind", &[x, m]),
            "sqrt(1 - sin(x)^2/2)",
        ),
        (
            of("elliptic_integral_third_kind", &[x, n, m]),
            "1/((1 + 2*sin(x)^2/3)*sqrt(1 - sin(x)^2/2))",
        ),
    ]
}

#[test]
#[ignore = "slow: roots of sines need boxes at every point"]
fn elliptic_integrals_check_in_the_amplitude() {
    with_ctx(|ctx| {
        let x = real(ctx, "x");
        let cases = elliptic_integrals(ctx);
        for (index, &(e, slope)) in cases.iter().enumerate() {
            let level = check(ctx, e, x, 1, parse(ctx, slope))?;
            assert_eq!(level, EvidenceLevel::NumericallyChecked, "{slope}");
            let (_, other) = cases[(index + 1) % cases.len()];
            assert!(refuted(check(ctx, e, x, 1, parse(ctx, other))), "{other}");
        }
        Ok(())
    });
}
