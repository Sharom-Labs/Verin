//! Expansions of the elementary functions, against coefficients known
//! independently (standard tables, and products of known series).

use crate::engine::*;
use crate::support::with_ctx;

use super::assert_terms;

#[test]
fn exponential_and_logarithm_at_zero() {
    with_ctx(|ctx| {
        assert_terms(ctx, "exp(x)", "4", "1 + x + x^2/2 + x^3/6 + x^4/24");
        assert_terms(ctx, "log(1 + x)", "4", "x - x^2/2 + x^3/3 - x^4/4");
        assert_terms(ctx, "exp(2*x)", "3", "1 + 2*x + 2*x^2 + 4*x^3/3");
        Ok(())
    });
}

#[test]
fn trigonometric_functions_at_zero() {
    with_ctx(|ctx| {
        assert_terms(ctx, "sin(x)", "5", "x - x^3/6 + x^5/120");
        assert_terms(ctx, "cos(x)", "4", "1 - x^2/2 + x^4/24");
        assert_terms(ctx, "tan(x)", "5", "x + x^3/3 + 2*x^5/15");
        Ok(())
    });
}

#[test]
fn hyperbolic_functions_at_zero() {
    with_ctx(|ctx| {
        assert_terms(ctx, "sinh(x)", "5", "x + x^3/6 + x^5/120");
        assert_terms(ctx, "cosh(x)", "4", "1 + x^2/2 + x^4/24");
        assert_terms(ctx, "tanh(x)", "5", "x - x^3/3 + 2*x^5/15");
        Ok(())
    });
}

#[test]
fn inverse_functions_at_zero() {
    with_ctx(|ctx| {
        assert_terms(ctx, "arcsin(x)", "5", "x + x^3/6 + 3*x^5/40");
        assert_terms(ctx, "arctan(x)", "5", "x - x^3/3 + x^5/5");
        assert_terms(ctx, "arsinh(x)", "5", "x - x^3/6 + 3*x^5/40");
        assert_terms(ctx, "artanh(x)", "5", "x + x^3/3 + x^5/5");
        assert_terms(ctx, "arccos(x)", "3", "pi/2 - x - x^3/6");
        Ok(())
    });
}

#[test]
fn powers_and_quotients() {
    with_ctx(|ctx| {
        assert_terms(ctx, "1/(1 - x)", "3", "1 + x + x^2 + x^3");
        assert_terms(ctx, "sqrt(1 + x)", "3", "1 + x/2 - x^2/8 + x^3/16");
        assert_terms(ctx, "(1 + x)^(1/3)", "2", "1 + x/3 - x^2/9");
        assert_terms(
            ctx,
            "(1 + x)^5",
            "7",
            "1 + 5*x + 10*x^2 + 10*x^3 + 5*x^4 + x^5",
        );
        Ok(())
    });
}

#[test]
fn logarithmic_quotient_retains_high_order_coefficients() {
    use crate::engine::*;
    use crate::support::parse;

    with_ctx(|ctx| {
        let jet = super::series(
            ctx,
            "log(1+x)/(1-x-x^2)",
            "0",
            "64",
            SeriesExpansionSide::Both,
        )?;
        let coefficient = ctx.coefficient_of(jet, parse(ctx, "x^64"), Default::default())?;
        // The alternating 1/k log coefficients convolved with Fibonacci numbers.
        let expected = parse(
            ctx,
            "1924541956003342883145689141958591833/232958991941442811332288",
        );
        assert_eq!(coefficient, expected);
        Ok(())
    });
}

#[test]
fn laurent_series() {
    use super::assert_terms_with_residual;
    with_ctx(|ctx| {
        // The terms agree on the punctured domain, not through the pole.
        let punctured_zero = "0  (x ≠ 0)";
        assert_terms_with_residual(
            ctx,
            "1/sin(x)",
            "3",
            "1/x + x/6 + 7*x^3/360",
            punctured_zero,
        );
        assert_terms_with_residual(
            ctx,
            "1/x^2 + 1/x + exp(x)",
            "1",
            "x^-2 + x^-1 + 1 + x",
            punctured_zero,
        );
        assert_terms(ctx, "(sin(x) - x)/x^3", "2", "-1/6 + x^2/120");
        Ok(())
    });
}

#[test]
fn compositions() {
    with_ctx(|ctx| {
        assert_terms(ctx, "exp(sin(x))", "4", "1 + x + x^2/2 - x^4/8");
        assert_terms(ctx, "log(cos(x))", "4", "-x^2/2 - x^4/12");
        assert_terms(ctx, "sin(sin(x))", "3", "x - x^3/3");
        Ok(())
    });
}

#[test]
fn inverse_composition_respects_the_local_branch() {
    use crate::engine::*;
    use crate::support::parse;

    with_ctx(|ctx| {
        assert_terms(ctx, "arctan(tan(x+x^2))", "64", "x+x^2");
        let other_branch =
            super::series(ctx, "arctan(tan(x))", "pi", "16", SeriesExpansionSide::Both)?;
        assert_eq!(
            ctx.without_big_o(other_branch, Default::default())?,
            parse(ctx, "x-pi")
        );
        Ok(())
    });
}

#[test]
fn symbolic_coefficients() {
    with_ctx(|ctx| {
        assert_terms(ctx, "exp(a*x)", "2", "1 + a*x + a^2*x^2/2");
        assert_terms(ctx, "sin(x + b)", "2", "sin(b) + cos(b)*x - sin(b)*x^2/2");
        // Defined only where a ≠ 0 (at a = 0 the expansion is 1/x), and
        // the result says so.
        let terms = super::terms(ctx, "1/(a + x)", "1");
        assert_eq!(crate::support::text(ctx, terms), "-x/a² + 1/a  (a ≠ 0)");
        Ok(())
    });
}

/// The condition is stated where the terms kept don't mention it.
#[test]
fn a_parameter_divided_by_stays_nonzero() {
    with_ctx(|ctx| {
        let both = SeriesExpansionSide::Both;
        let short = super::series(ctx, "1/(a*x + 1)", "infinity", "0", both)?;
        assert_eq!(crate::support::text(ctx, short), "O(1/x, x → ∞)  (a ≠ 0)");
        let stated = super::series(ctx, "1/(a*x + 1)", "infinity", "1", both)?;
        assert_eq!(
            crate::support::text(ctx, stated),
            "1/(a·x) + O(1/x², x → ∞)"
        );
        Ok(())
    });
}

/// The term that shows `a` lies past the order.
#[test]
fn a_parameter_past_the_order_keeps_its_domain() {
    with_ctx(|ctx| {
        let both = SeriesExpansionSide::Both;
        let short = super::series(ctx, "1 + x^9/a", "0", "5", both)?;
        let shown = crate::support::text(ctx, short);
        assert!(shown.ends_with("  (a ≠ 0)"), "{shown}");
        let long = super::series(ctx, "1 + x^3/a", "0", "5", both)?;
        let shown = crate::support::text(ctx, long);
        assert!(!shown.contains("≠"), "{shown}");
        Ok(())
    });
}

/// `1/(a·x)` states `a ≠ 0`; what is computed from it keeps saying so where
/// that term is gone.
#[test]
fn a_condition_survives_the_term_that_states_it() {
    with_ctx(|ctx| {
        let both = SeriesExpansionSide::Both;
        let one = super::series(ctx, "1/(a*x + 1)", "infinity", "1", both)?;
        let other = super::series(ctx, "-1/(a*x + 2)", "infinity", "1", both)?;
        let text = |e| crate::support::text(ctx, e);
        assert_eq!(text(one), "1/(a·x) + O(1/x², x → ∞)");
        let sum = ctx.series_add(one, other, Default::default())?;
        assert_eq!(text(sum), "O(1/x², x → ∞)  (a ≠ 0)");
        assert_eq!(
            text(ctx.big_o(one, Default::default())?),
            "O(1/x², x → ∞)  (a ≠ 0)"
        );
        let unit = crate::support::parse(ctx, "1");
        assert_eq!(
            text(ctx.coefficient_of(one, unit, Default::default())?),
            "0  (a ≠ 0)"
        );
        let first = crate::support::parse(ctx, "1/x");
        assert_eq!(
            text(ctx.coefficient_of(one, first, Default::default())?),
            "1/a"
        );
        Ok(())
    });
}

/// A polynomial in logarithms that is not zero has no zeros near the point.
#[test]
fn divisors_in_logarithms() {
    with_ctx(|ctx| {
        let right = SeriesExpansionSide::Right;
        for (input, terms) in [
            ("1/(1 + 1/log(x))", "1/(1 + 1/log(x))"),
            ("1/log(log(x))", "1/log(log(x))"),
        ] {
            let result = super::series(ctx, input, "0", "1", right)?;
            let got = ctx.without_big_o(result, Default::default())?;
            let expected = crate::support::parse(ctx, terms);
            assert_eq!(
                crate::support::text(ctx, got),
                crate::support::text(ctx, expected)
            );
        }
        Ok(())
    });
}

#[test]
fn puiseux_series() {
    with_ctx(|ctx| {
        // SymPy's test_rs_series states these expansions explicitly.
        assert_terms(
            ctx,
            "tan(x^(2/5) + x^(2/3) + x)",
            "9/5",
            "x^(9/5) + x^(26/15) + x^(22/15) + x^(6/5)/3 + x + x^(2/3) + x^(2/5)",
        );
        assert_terms(
            ctx,
            "exp(x^(2/5) + x^(2/3) + x)",
            "4/5",
            "x^(4/5)/2 + x^(2/3) + x^(2/5) + 1",
        );
        Ok(())
    });
}

#[test]
fn a_high_order_power_keeps_fractional_coefficients_after_integral_ones() {
    with_ctx(|ctx| {
        assert_terms(
            ctx,
            "sqrt(1 + 2*x^20 + 3*x^40)",
            "64",
            "1 + x^20 + x^40 - x^60",
        );
        assert_terms(ctx, "sqrt(1 + x^40)", "64", "1 + x^40/2");
        Ok(())
    });
}

fn shifted_power(power: u32, up_to: &str) {
    use crate::engine::*;

    with_ctx(|ctx| {
        let expand =
            |input: &str| super::series(ctx, input, "0", up_to, SeriesExpansionSide::Right);
        let terms = |jet| ctx.without_big_o(jet, Default::default());
        let shifted = expand(&format!("sqrt(x^{power} * exp(x))"))?;
        let factored = expand(&format!("x^({power}/2) * exp(x/2)"))?;
        assert_eq!(terms(shifted)?, terms(factored)?);
        assert_eq!(
            ctx.big_o(shifted, Default::default())?,
            ctx.big_o(factored, Default::default())?
        );
        Ok(())
    });
}

#[test]
fn a_shifted_exponential_keeps_every_term_below_its_order() {
    use crate::engine::*;

    with_ctx(|ctx| {
        let jet = super::series(ctx, "x^46 * exp(x)", "0", "49", SeriesExpansionSide::Right)?;
        let terms = "x^46 + x^47 + x^48/2 + x^49/6";
        assert_eq!(
            ctx.without_big_o(jet, Default::default())?,
            super::parse(ctx, terms)
        );
        Ok(())
    });
}

#[test]
fn a_puiseux_power_keeps_relative_precision_after_a_large_shift() {
    shifted_power(31, "37/2");
}

#[test]
#[ignore = "slow: more terms of both series"]
fn a_puiseux_power_keeps_relative_precision_after_a_larger_shift() {
    shifted_power(41, "49/2");
}

/// The exponent `log(1 + sin(x))/x²` has a pole that its first expansion
/// only shows as `O(1/x)`; taking its constant term as zero made the whole
/// product vanish.
#[test]
fn a_pole_hidden_in_a_remainder_is_an_essential_singularity() {
    with_ctx(|ctx| {
        for (input, up_to) in [
            ("x^2*(1 + sin(x))^(1/x^2)", "0"),
            ("exp(1/sin(x))", "-2"),
            ("sin(1/sin(x))", "-2"),
        ] {
            let result = super::series(ctx, input, "0", up_to, SeriesExpansionSide::Right);
            assert!(result.is_err(), "{input}");
        }
        // A regular argument still expands below its constant term.
        super::series(ctx, "exp(sin(x))", "0", "-2", SeriesExpansionSide::Both)?;
        Ok(())
    });
}
