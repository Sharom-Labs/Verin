//! Special functions as building blocks, in expansions and in limits.

use verin_calculus::asymptotics::Approach;

use super::{at_infinity, complete, expansion, refused};
use crate::engine::*;
use crate::limit::{limit_declared, limit_in, real_limit};
use crate::support::with_ctx;

/// DLMF 5.11.3.
#[test]
fn stirling() {
    at_infinity(
        "gamma_function(x)*exp(x - x*log(x))*sqrt(x)/sqrt(2*pi)",
        &["1", "1/(12*x)", "1/(288*x^2)"],
        "1/x^3",
    );
}

/// The exponential scales of the two gamma functions cancel, and so do all
/// terms but the powers.
#[test]
fn a_difference_of_log_gamma_functions_in_an_exponent() {
    at_infinity(
        "exp(log_gamma(x + 1/2) - log_gamma(x))",
        &["sqrt(x)"],
        "x^(-1/2)",
    );
}

#[test]
#[ignore = "slow: two exponential scales"]
fn a_ratio_of_gamma_functions() {
    at_infinity(
        "gamma_function(x + 1/2)/gamma_function(x)",
        &["sqrt(x)", "-1/(8*sqrt(x))", "1/(128*x^(3/2))"],
        "x^(-5/2)",
    );
}

#[test]
#[ignore = "slow: two exponential scales"]
fn a_shift_by_an_integer_is_exact() {
    at_infinity(
        "gamma_function(x + 2)/gamma_function(x)",
        &["x^2", "x"],
        "0",
    );
}

#[test]
fn gaussian_and_exponential_tails() {
    at_infinity(
        "complementary_error_function(x)*exp(x^2)*sqrt(pi)*x",
        &["1", "-1/(2*x^2)", "3/(4*x^4)"],
        "1/x^6",
    );
    at_infinity(
        "exponential_integral(x)*exp(-x)*x",
        &["1", "1/x", "2/x^2"],
        "1/x^3",
    );
}

/// `aₙ(ν)` with a symbolic order: each coefficient may vanish for some `ν`
/// (`ν = ±1/2`), and the statement is true there too.
#[test]
fn a_bessel_function_of_symbolic_order() {
    with_ctx(|ctx| {
        crate::support::declare(ctx, &[("n", "Reals")]);
        let input = "modified_bessel_first_kind(x, n)*exp(-x)*sqrt(2*pi*x)";
        let found = complete(expansion(ctx, input, Approach::Infinity, 2));
        let second = found.terms[1].coefficient;
        let expected = crate::support::parse(ctx, "-(4*n^2 - 1)/8");
        assert!(super::equal(ctx, second, expected));
        assert!(found.conditions.is_empty());
        let sector = found.special_functions[0].sector.clone().unwrap();
        assert_eq!(sector, Rational::from_i128_ratio(1, 2).unwrap());
        Ok(())
    });
}

/// Corless et al. 1996, equation 4.18.
#[test]
fn lamberts_function() {
    at_infinity(
        "lambert_w(x, 0)",
        &[
            "log(x)",
            "-log(log(x))",
            "log(log(x))/log(x)",
            "log(log(x))^2/(2*log(x)^2)",
        ],
        "log(log(x))/log(x)^2",
    );
}

#[test]
fn what_has_no_expansion_is_refused() {
    // Poles accumulate at -∞, and the order varies.
    for input in [
        "gamma_function(-x)",
        "modified_bessel_first_kind(x, x)",
        "log_gamma(x + exp(-x)) - log_gamma(x)",
    ] {
        refused(input);
    }
}

/// Cancellation below the leading term.
fn limit_is(input: &str, answer: &str) {
    let got = real_limit(input, "infinity", LimitSide::Both);
    assert_eq!(got, answer, "{input}");
}

/// Not -√(2·π): the exponential of the difference of the two exponents is
/// bounded, though that of each part is not.
#[test]
fn a_bounded_difference_of_growing_exponents() {
    limit_is("exp(log_gamma(x + 1/2) - x*log(x) + x) - sqrt(2*pi)", "0");
}

#[test]
#[ignore = "slow: two exponential scales"]
fn a_ratio_of_gamma_functions_less_its_leading_term() {
    limit_is("exp(log_gamma(x + 1/2) - log_gamma(x)) - sqrt(x)", "0");
    limit_is("gamma_function(x + 1/2)/gamma_function(x) - sqrt(x)", "0");
    limit_is(
        "sqrt(x)*(gamma_function(x + 1/2)/gamma_function(x) - sqrt(x))",
        "-1/8",
    );
}

#[test]
#[ignore = "slow: products of oscillating series"]
fn squares_of_two_bessel_functions() {
    limit_is(
        "x*(bessel_first_kind(x, 0)^2 + bessel_second_kind(x, 0)^2)",
        "2/π",
    );
}

#[test]
fn a_logarithmic_integral_less_its_leading_term() {
    limit_is("(logarithmic_integral(x)*log(x)/x - 1)*log(x)", "1");
}

#[test]
fn a_digamma_function_less_its_leading_term() {
    limit_is("x*(polygamma(x, 0) - log(x))", "-1/2");
}

#[test]
fn an_error_function_less_its_leading_term() {
    limit_is(
        "x*(1 - sqrt(pi)*x*exp(x^2)*complementary_error_function(x))*x",
        "1/2",
    );
}

#[test]
fn a_lambert_function_less_its_leading_terms() {
    limit_is("lambert_w(x, 0) - log(x) + log(log(x))", "0");
}

fn vanishes_with_its_parameter(input: &str, expected: &str) {
    with_ctx(|ctx| {
        crate::support::declare(ctx, &[("x", "Reals"), ("a", "Reals")]);
        let got = limit_in(ctx, input, "infinity", LimitSide::Both)?;
        assert!(super::equal(ctx, got, crate::support::parse(ctx, expected)));
        Ok(())
    });
}

#[test]
fn a_limit_with_a_parameter_that_may_vanish_needs_no_condition() {
    vanishes_with_its_parameter("(polygamma(x, 0) - log(x))*x*a", "-a/2");
}

#[test]
#[ignore = "slow: two series of log_gamma"]
fn a_limit_of_log_gamma_functions_with_a_parameter_needs_no_condition() {
    vanishes_with_its_parameter("(log_gamma(x + 1/2) - log_gamma(x) - log(x)/2)*x*a", "-a/8");
}

/// The same inside an exponential and a sine.
#[test]
fn a_bounded_argument_with_a_parameter_needs_no_condition() {
    with_ctx(|ctx| {
        crate::support::declare(ctx, &[("x", "Reals"), ("a", "Reals")]);
        for input in ["exp(a/x) + 1/x", "cos(a/x) + 1/x"] {
            let found = complete(expansion(ctx, input, Approach::Infinity, 1));
            assert!(found.conditions.is_empty(), "{input}");
        }
        Ok(())
    });
}

/// One call computes with atoms for the first and elements for the second.
#[test]
fn several_expansions_share_one_call() {
    with_ctx(|ctx| {
        for input in ["polygamma(x, 0)", "exp(x) + exp(x^2)"] {
            complete(expansion(ctx, input, Approach::Infinity, 2));
        }
        Ok(())
    });
}

/// From the right only: on the left the square root is not real.
fn cancels_from_the_right(input: &str, answer: &str) {
    assert_eq!(real_limit(input, "0", LimitSide::Right), answer);
    for side in [LimitSide::Left, LimitSide::Both] {
        assert!(real_limit(input, "0", side).starts_with("limit("));
    }
}

/// On the left the square root is not real.
#[test]
fn a_cancellation_at_a_finite_point() {
    let input = "(polygamma(1/x, 0) + log(x))/sqrt(x)";
    assert_eq!(real_limit(input, "0", LimitSide::Right), "0");
}

#[test]
fn a_cancellation_is_none_where_it_is_not_real() {
    let input = "(polygamma(1/x, 0) + log(x))/sqrt(x)";
    assert!(real_limit(input, "0", LimitSide::Left).starts_with("limit("));
}

#[test]
#[ignore = "slow: two exponential scales"]
fn cancellations_at_a_finite_point_from_all_sides() {
    cancels_from_the_right("(polygamma(1/x, 0) + log(x))/sqrt(x)", "0");
    cancels_from_the_right(
        "gamma_function(1/x + 1/2)/gamma_function(1/x) - 1/sqrt(x)",
        "0",
    );
}

fn with_parameter(input: &str, answer: &str) {
    let symbols = [("x", "Reals"), ("b", "Reals")];
    let got = limit_declared(&symbols, input, "infinity", LimitSide::Both);
    assert_eq!(got, answer, "{input}");
}

#[test]
fn a_limit_keeps_the_domain_of_a_canceled_parameter() {
    with_parameter(
        "x*(polygamma(x, 0) - log(x)) + log(b) - log(b)",
        "-1/2  (b ≠ 0)",
    );
}

#[test]
fn a_parameter_in_a_factor_shows_its_domain() {
    with_parameter("log(b)*x*(polygamma(x, 0) - log(x))", "-log(b)/2");
}

#[test]
fn oscillation_keeps_the_domain_of_its_parameters() {
    with_parameter(
        "x*sin(x) + 1/b",
        "Piecewise((no_limit(x·sin(x) + 1/b, x, ∞, oscillation_bounds(-∞, ∞)), b ≠ 0), \
         otherwise=limit(x·sin(x) + 1/b, x, ∞))",
    );
    with_parameter(
        "x + sin(x)/b",
        "Piecewise((∞, b ≠ 0), otherwise=limit(x + sin(x)/b, x, ∞))",
    );
}

#[test]
#[ignore = "slow: two exponential scales"]
fn a_ratio_of_gamma_functions_keeps_the_domain_of_its_parameters() {
    let ratio = "sqrt(x)*(gamma_function(x + 1/2)/gamma_function(x) - sqrt(x))";
    with_parameter(&format!("{ratio} + log(b) - log(b)"), "-1/8  (b ≠ 0)");
    with_parameter(&format!("log(b)*{ratio}"), "-log(b)/8");
}

/// A limit that stays undecided for each sign of a parameter is not split.
#[test]
fn an_undecided_limit_is_stated_once() {
    let symbols = [("x", "Reals"), ("a", "Reals")];
    let got = limit_declared(&symbols, "x*(a + sin(x))", "infinity", LimitSide::Both);
    assert_eq!(got, "limit(x·(a + sin(x)), x, ∞)");
}
