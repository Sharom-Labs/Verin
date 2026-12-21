//! Properties: the series of a product is the product of the series, a
//! composition's series is the composed series, and every Taylor claim is
//! confirmed by the independent `taylor_coefficients` checker.

use crate::engine::*;

use super::series;
use crate::support::{parse, with_ctx};

fn checker(ctx: &Ctx<'_>, input: &str, up_to: &str, result: Expr) -> Result<EvidenceLevel, Error> {
    let checkers = ctx
        .registry()
        .checkers(ctx.operation("series_expansion").unwrap());
    assert_eq!(checkers.len(), 1);
    let inputs = [
        Value::Expr(parse(ctx, input)),
        Value::Expr(parse(ctx, "x")),
        Value::Expr(parse(ctx, "0")),
        Value::Expr(parse(ctx, up_to)),
        Value::Text("both".into()),
    ];
    checkers[0](ctx, &inputs, &Value::Expr(result))
}

fn product_of_terms(ctx: &Ctx<'_>, a: &str, b: &str, up_to: &str) -> Expr {
    let f = series(ctx, a, "0", up_to, SeriesExpansionSide::Both).unwrap();
    let g = series(ctx, b, "0", up_to, SeriesExpansionSide::Both).unwrap();
    let f = ctx.without_big_o(f, WithoutBigOOptions::default()).unwrap();
    let g = ctx.without_big_o(g, WithoutBigOOptions::default()).unwrap();
    let product = ctx.multiply(f, g).unwrap();
    let product = ctx.expand(product, ExpandOptions::default()).unwrap();
    ctx.force(product).unwrap()
}

/// The truncated product agrees with the product's series below the
/// remainder: compared through the series of the product of the
/// truncations.
fn assert_product_rule(a: &str, b: &str) {
    with_ctx(|ctx| {
        let product = product_of_terms(ctx, a, b, "4");
        let whole = series(
            ctx,
            &format!("({a})*({b})"),
            "0",
            "4",
            SeriesExpansionSide::Both,
        )?;
        let text = crate::support::text(ctx, product);
        let again = series(ctx, &text, "0", "4", SeriesExpansionSide::Both)?;
        assert_eq!(again, whole, "{a} times {b}");
        Ok(())
    });
}

#[test]
fn series_of_a_product_is_the_product_of_series() {
    assert_product_rule("exp(x)", "sin(x)");
}

#[test]
fn series_of_a_product_with_a_pole_factor_is_the_product_of_series() {
    assert_product_rule("cos(x)", "1/(1 - x)");
}

#[test]
fn series_of_a_product_with_a_branch_factor_is_the_product_of_series() {
    assert_product_rule("sqrt(1 + x)", "log(1 + x)");
}

#[test]
fn product_with_unbounded_series_agrees_with_the_direct_expansion() {
    with_ctx(|ctx| {
        let side = SeriesExpansionSide::Right;
        for (finite, cutoff, lazy, whole, shifted_cutoff) in [
            ("x^2", "2", "x^4", "x^6", "6"),
            ("x^2+x^3", "3", "x^128", "x^130+x^131", "131"),
            ("1+x", "1", "(sin(x)-x)/x^5", "(1+x)*(sin(x)-x)/x^5", "-1"),
            ("x", "2", "sqrt(x)*cos(x)", "x^(3/2)*cos(x)", "3"),
        ] {
            let a = series(ctx, finite, "0", cutoff, side)?;
            let b = series(ctx, lazy, "0", "infinity", side)?;
            let expected = series(ctx, whole, "0", shifted_cutoff, side)?;
            for (left, right) in [(a, b), (b, a)] {
                let product = ctx.series_multiply(left, right, Default::default())?;
                let terms = |jet| ctx.without_big_o(jet, Default::default());
                assert_eq!(terms(product)?, terms(expected)?, "{finite} times {lazy}");
                assert_eq!(
                    ctx.big_o(product, Default::default())?,
                    ctx.big_o(expected, Default::default())?,
                    "{finite} times {lazy}"
                );
            }
        }
        Ok(())
    });
}

#[test]
fn composition_matches_the_composed_series() {
    with_ctx(|ctx| {
        // exp(sin(x)) through x⁴ equals exp applied to sin's series.
        let direct = series(ctx, "exp(sin(x))", "0", "4", SeriesExpansionSide::Both)?;
        let composed = series(ctx, "exp(x - x^3/6)", "0", "4", SeriesExpansionSide::Both)?;
        assert_eq!(direct, composed);
        Ok(())
    });
}

#[test]
fn taylor_claims_are_proved_without_parameters() {
    with_ctx(|ctx| {
        for (input, up_to) in [
            ("1/(1 - x)", "5"),
            ("(1 + x)^(1/3)", "3"),
            ("(2 + x)/(1 + x^2)", "4"),
        ] {
            let s = series(ctx, input, "0", up_to, SeriesExpansionSide::Both)?;
            assert_eq!(
                checker(ctx, input, up_to, s)?,
                EvidenceLevel::VerinProved,
                "{input}"
            );
        }
        // exp at a vanishing argument now has an exact jet.
        let s = series(ctx, "exp(x)", "0", "4", SeriesExpansionSide::Both)?;
        assert_eq!(checker(ctx, "exp(x)", "4", s)?, EvidenceLevel::VerinProved);
        Ok(())
    });
}

#[test]
fn a_wrong_coefficient_is_refuted() {
    with_ctx(|ctx| {
        let wrong = parse(ctx, "truncated_series(x, 0, 0, 0, 3, 0, 1, 1, 1/3)");
        let result = checker(ctx, "exp(x)", "2", wrong);
        assert!(matches!(
            result,
            Err(Error {
                kind: ErrorKind::ClaimRefuted { .. },
                ..
            })
        ));
        Ok(())
    });
}

#[test]
#[ignore = "slow: boxes for transcendental values at sample points"]
fn taylor_claims_with_parameters_are_checked_at_points() {
    with_ctx(|ctx| {
        for (input, up_to) in [
            ("sin(x)", "5"),
            ("exp(a*x)", "3"),
            ("sin(x + b)", "3"),
            ("log(1 + x)", "4"),
        ] {
            let s = series(ctx, input, "0", up_to, SeriesExpansionSide::Both)?;
            let level = checker(ctx, input, up_to, s)?;
            assert!(
                level <= EvidenceLevel::NumericallyChecked,
                "{input}: {level:?}"
            );
        }
        Ok(())
    });
}

/// The Taylor expansions of the `test_rs_series` benchmark workloads
/// (`benchmarks/workloads/sympy-ring-series.json`, with `a` renamed `x`
/// and `x` renamed `y`): the checker confirms the stored results.
#[test]
#[ignore = "slow: boxes for transcendental values at sample points"]
fn the_benchmark_expansions_are_confirmed_by_the_checker() {
    with_ctx(|ctx| {
        for (input, up_to) in [
            ("x", "4"),
            ("sin(x)", "4"),
            ("sin(x) + cos(x)", "4"),
            ("sin(x)*cos(x)", "4"),
            ("(sin(x) - x)*(cos(x^2) + x^4/2)", "9"),
            ("sin(x^2/2 + x/3) + cos(x/5)*sin(x/2)^3", "4"),
            ("sin(y^2 + x)*(cos(y^3 - 1) - x - x^2)", "4"),
            ("sin(x^2 - x/3 + 2)^5*exp(x^3 - x/2)", "9"),
            ("sin(x + b + c)", "4"),
            ("tan(sin(x^2 + 4) + b + c)", "5"),
            ("sin(x)/7", "4"),
        ] {
            let s = series(ctx, input, "0", up_to, SeriesExpansionSide::Both)?;
            let level = checker(ctx, input, up_to, s)?;
            assert!(
                level <= EvidenceLevel::NumericallyChecked,
                "{input}: {level:?}"
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: checks several expansions through the operation recorder"]
fn exact_valuations_log_coefficients_and_parameters() {
    use SeriesExpansionSide::{Both, Left, Right};
    with_ctx(|ctx| {
        for (input, point, order, side) in [
            ("1/sin(x)", "0", "3", Both),
            ("1/(x^8*(1-x))", "0", "2", Both),
            ("x^x", "0", "3", Right),
            ("x^(-3/2)*exp(x)", "0", "3/2", Right),
            ("(1+x)^a", "0", "3", Both),
            ("(exp(x)-1)/x^2", "0", "2", Both),
            ("sqrt(x+x^2)", "0", "5/2", Right),
            ("sqrt(x^2+x^3)", "0", "2", Left),
            ("log(x+x^2)", "0", "2", Both),
            ("log(x)^2/x", "0", "1", Right),
            ("exp(a*x)/x", "0", "3", Both),
            ("1/(x-2)^2", "2", "1", Both),
            ("sin(1/x)", "-infinity", "4", Both),
            ("log(x)", "infinity", "2", Both),
            ("log(1+1/x)", "infinity", "3", Both),
        ] {
            let (res, r) =
                verin_checking::record(ctx, |ctx| series(ctx, input, point, order, side));
            let value = res?;
            let cert = r.certificate(ctx, value)?;
            assert_eq!(
                verin_checking::check_certificate(ctx, &cert)?,
                EvidenceLevel::VerinProved,
                "{input}: {}",
                crate::support::text(ctx, value)
            );
        }
        Ok(())
    });
}

#[test]
fn the_log_weight_at_the_cutoff_is_inclusive() {
    with_ctx(|ctx| {
        let correct = parse(ctx, "truncated_series(x, 0, 0, 2, 2, 2)");
        assert_eq!(
            checker(ctx, "x^2*log(x)^2", "1", correct)?,
            EvidenceLevel::VerinProved
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: property over Laurent shifts and truncation orders"]
fn cancellation_preserves_all_coefficients_before_the_cutoff() {
    with_ctx(|ctx| {
        for m in 1..=6 {
            let input = format!("(exp(x)-1)/x^{m}");
            for order in [1, 3, 5] {
                let bound = order.to_string();
                let result = series(ctx, &input, "0", &bound, SeriesExpansionSide::Both)?;
                assert_eq!(
                    checker(ctx, &input, &bound, result)?,
                    EvidenceLevel::VerinProved,
                    "{input} through {bound}"
                );
            }
        }
        Ok(())
    });
}

#[test]
fn a_missing_log_at_the_remainder_order_is_refuted() {
    with_ctx(|ctx| {
        let wrong = parse(ctx, "truncated_series(x, 0, 0, 2, 2, 0)");
        assert!(matches!(
            checker(ctx, "x^2*log(x)", "1", wrong),
            Err(Error {
                kind: ErrorKind::ClaimRefuted { .. },
                ..
            })
        ));
        Ok(())
    });
}

#[test]
fn a_gruntz_log_override_specializes_the_leading_coefficient() {
    use verin_checking::checkers::derivatives::series::exact_leading;
    with_ctx(|ctx| {
        let lead = exact_leading(
            ctx,
            parse(ctx, "x^(1/2)*(log(x)^2+a)"),
            parse(ctx, "x"),
            parse(ctx, "0"),
            1,
            Some(parse(ctx, "-y")),
        )?
        .unwrap();
        assert_eq!(ctx.rational(lead.exponent)?, parse(ctx, "1/2"));
        assert_eq!(lead.by_log_power, [(0, parse(ctx, "y^2+a"))]);
        Ok(())
    });
}

#[test]
fn a_series_cannot_relabel_its_path_or_hide_the_variable() {
    with_ctx(|ctx| {
        for node in [
            "truncated_series(x, 0, 1, 1, 2, 0, 1)",
            "truncated_series(x, 1, 0, 0, 2, 0, 1, 1)",
            "truncated_series(x, 0, 0, 1, 1, 0)",
            "truncated_series(x, 0, 0, 0, 2, 0, x, 0)",
        ] {
            assert_eq!(
                checker(ctx, "x", "1", parse(ctx, node))?,
                EvidenceLevel::Unsupported,
                "{node}"
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: exact high-order exponential product identity"]
fn exponential_of_a_sum_agrees_with_the_product_at_high_order() {
    with_ctx(|ctx| {
        let expand = |input| series(ctx, input, "0", "36", SeriesExpansionSide::Both);
        let sum = expand("exp(sin(x) + x/2)")?;
        let a = expand("exp(sin(x))")?;
        let b = expand("exp(x/2)")?;
        assert_eq!(
            ctx.series_multiply(a, b, SeriesMultiplyOptions::default())?,
            sum
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: exact high-order quotient and product identities"]
fn high_order_quotients_multiply_back_to_the_numerator() {
    with_ctx(|ctx| {
        let expand = |input| series(ctx, input, "0", "52", SeriesExpansionSide::Both);
        for (quotient, denominator, numerator) in [
            ("tan(x)", "cos(x)", "sin(x)"),
            ("log(1+x)/(1-x-x^2)", "1-x-x^2", "log(1+x)"),
        ] {
            let q = expand(quotient)?;
            let d = expand(denominator)?;
            assert_eq!(
                ctx.series_multiply(q, d, SeriesMultiplyOptions::default())?,
                expand(numerator)?
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: checks every Taylor and Puiseux coefficient against the derivative"]
fn dense_logarithms_keep_the_full_taylor_and_puiseux_jet() {
    with_ctx(|ctx| {
        let tangent = series(ctx, "-tan(x)", "0", "34", SeriesExpansionSide::Both)?;
        for (input, cutoff, divisor) in [("log(cos(x))", "35", 1), ("log(cos(sqrt(x)))", "35/2", 2)]
        {
            let logarithm = series(ctx, input, "0", cutoff, SeriesExpansionSide::Right)?;
            let constant = ctx.coefficient_of(logarithm, parse(ctx, "1"), Default::default())?;
            assert_eq!(constant, parse(ctx, "0"));
            for k in 1..=35 {
                let coefficient = ctx.coefficient_of(
                    logarithm,
                    parse(ctx, &format!("x^({k}/{divisor})")),
                    Default::default(),
                )?;
                let derivative = ctx.coefficient_of(
                    tangent,
                    parse(ctx, &format!("x^{}", k - 1)),
                    Default::default(),
                )?;
                // Differentiate in the uniformizing variable (x or sqrt(x)).
                assert_eq!(
                    ctx.multiply(parse(ctx, &k.to_string()), coefficient)?,
                    derivative
                );
            }
        }
        Ok(())
    });
}
