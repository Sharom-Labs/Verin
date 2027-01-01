//! Special functions as building blocks, in expansions and in limits.

use verin_calculus::asymptotics::Approach;

use super::{at_infinity, complete, expansion, refused};
use crate::engine::*;
use crate::limit::{limit_in, real_limit};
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
fn a_ratio_of_gamma_functions() {
    at_infinity(
        "gamma_function(x + 1/2)/gamma_function(x)",
        &["sqrt(x)", "-1/(8*sqrt(x))", "1/(128*x^(3/2))"],
        "x^(-5/2)",
    );
}

#[test]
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
#[test]
fn limits_with_cancelling_special_functions() {
    for (input, answer) in [
        ("gamma_function(x + 1/2)/gamma_function(x) - sqrt(x)", "0"),
        ("x*(polygamma(x, 0) - log(x))", "-1/2"),
        (
            "x*(1 - sqrt(pi)*x*exp(x^2)*complementary_error_function(x))*x",
            "1/2",
        ),
        ("lambert_w(x, 0) - log(x) + log(log(x))", "0"),
    ] {
        let got = real_limit(input, "infinity", LimitSide::Both);
        assert_eq!(got, answer, "{input}");
    }
}

#[test]
fn a_limit_with_a_parameter_that_may_vanish_needs_no_condition() {
    with_ctx(|ctx| {
        crate::support::declare(ctx, &[("x", "Reals"), ("a", "Reals")]);
        let input = "(log_gamma(x + 1/2) - log_gamma(x) - log(x)/2)*x*a";
        let got = limit_in(ctx, input, "infinity", LimitSide::Both)?;
        assert!(super::equal(ctx, got, crate::support::parse(ctx, "-a/8")));
        Ok(())
    });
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
