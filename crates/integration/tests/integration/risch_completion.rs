//! Towers with tangents and arctangents. An answer counts by its
//! derivative, compared with the integrand at points, never by its text.
use crate::engine::*;
use crate::support::*;
use crate::transcendental::check_risch_attempts;
use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};

fn check_antiderivatives(domain: &str, inputs: &[&str]) {
    for &input in inputs {
        with_plain_ctx(|ctx| {
            declare(ctx, &[("x", domain)]);
            let x = parse(ctx, "x");
            let f = parse(ctx, input);
            let answer = integrate_with(ctx, f, "x", "risch")?;
            assert!(
                ctx.is_complete(answer, IsCompleteOptions::default())?,
                "{input}: {}",
                text(ctx, answer)
            );
            let back = ctx.force(ctx.derivative(answer, x, DerivativeOptions::default())?)?;
            for point in ["1/3", "2/3", "5/4"] {
                let at = |e| ctx.substitute(e, &[(x, parse(ctx, point))], Default::default());
                let delta = ctx.add(at(back)?, ctx.multiply(parse(ctx, "-1"), at(f)?)?)?;
                assert!(
                    match evaluate_closed(ctx, delta, 44)? {
                        ClosedEvaluation::Real(RealComponent::Exact(q)) => q.is_zero(),
                        ClosedEvaluation::Real(RealComponent::Enclosed(b)) => b.contains_zero(),
                        _ => false,
                    },
                    "{input} at {point}: {}",
                    text(ctx, answer)
                );
            }
            Ok(())
        });
    }
}

#[test]
#[ignore = "slow: towers with a tangent"]
fn a_tangent_times_a_polynomial() {
    check_antiderivatives("Reals", &["x*tan(x)^2"]);
}

#[test]
#[ignore = "slow: towers with a tangent"]
fn tangents_with_other_generators() {
    check_antiderivatives(
        "Reals",
        &[
            "x*sin(x)^2",
            "x^2*cos(x)^2",
            "x/cos(x)^2",
            "x/sin(x)^2",
            "x/(1+cos(x))",
            "exp(x)*sin(x)^2",
            "(1+x*cos(x))*exp(sin(x))",
            "log(cos(x))-x*tan(x)",
            "exp(x)*(1+tan(x)+tan(x)^2)",
            "cos(x)*log(sin(x))",
            "sin(x)*exp(x)*x",
        ],
    );
}

#[test]
#[ignore = "slow: towers with an arctangent"]
fn arctangents_with_other_generators() {
    check_antiderivatives(
        "Reals",
        &[
            "arctan(x)",
            "x*arctan(x)",
            "arctan(x)/x^2",
            "x*arctan(x)^2",
            "arctan(x)/(1+x^2)",
            "exp(x)*(arctan(x)+1/(1+x^2))",
            "1/((1+x^2)*arctan(x))",
        ],
    );
}

#[test]
#[ignore = "slow: hyperbolic functions through an exponential"]
fn hyperbolic_functions_with_a_polynomial() {
    check_antiderivatives("Reals", &["x*sinh(x)^2", "x/cosh(x)^2", "x*tanh(x)^2"]);
}

#[test]
fn a_tangent_with_a_moving_coefficient_is_not_elementary() {
    check_risch_attempts(&[("x*tan(x)", Some("coefficient of a tangent"))]);
}

#[test]
#[ignore = "slow: obstructions in towers with tangents and arctangents"]
fn obstructions_with_tangents_and_arctangents() {
    check_risch_attempts(&[
        ("sin(x)/x", Some("coupled differential system")),
        ("x/sin(x)", Some("normal pole is not constant")),
        ("1/(x+tan(x))", Some("normal pole is not constant")),
        ("exp(x)*tan(x)", Some("coefficient of a tangent")),
        ("exp(sin(x))", Some("power 1 of an exponential")),
        (
            "arctan(x)/x",
            Some("power 1 of a logarithm or an arctangent"),
        ),
        (
            "arctan(x)^2",
            Some("power 1 of a logarithm or an arctangent"),
        ),
        ("exp(x)*arctan(x)", Some("power 1 of an exponential")),
    ]);
}

/// `exp(log(x) + x)` is `x exp(x)`, so it is no new generator.
#[test]
#[ignore = "slow: a dependent tower"]
fn dependent_generators_get_no_claim() {
    check_risch_attempts(&[("1/(1+log(x)+exp(log(x)+x)+exp(x))", None)]);
}

/// The sign of a logarithm's argument is free. `log(-cos(x))` would leave out
/// the points near 0.
#[test]
#[ignore = "slow: a tower with a tangent"]
fn logarithms_of_circular_functions_are_defined_near_zero() {
    let answer = integral("x/cos(x)^2");
    assert!(answer.contains("log(cos(x))"), "{answer}");
}
