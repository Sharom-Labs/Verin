//! The tower algorithm by itself: what it admits, what it proves, integrals
//! with functions that are not elementary, and letters as constants. The
//! antiderivatives were checked numerically outside Verin.
use crate::engine::*;
use crate::support::*;
use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
use verin_integration::{TowerIntegral, integrate_over_tower};

fn over_tower(ctx: &Ctx<'_>, input: &str) -> Result<TowerIntegral, Error> {
    integrate_over_tower(ctx, parse(ctx, input), parse(ctx, "x"))
}

/// The derivative of `answer` is `input` at two or more of six points, with the
/// letters at the given values. `Ei` of an argument that is not known to be
/// real has a cut, where the derivative is undefined.
fn check_derivative(
    ctx: &Ctx<'_>,
    input: &str,
    answer: Expr,
    letters: &[(&str, &str)],
) -> Result<(), Error> {
    let x = parse(ctx, "x");
    let f = parse(ctx, input);
    let back = ctx.force(ctx.derivative(answer, x, DerivativeOptions::default())?)?;
    let mut compared = 0;
    for point in ["5/4", "27/10", "1/10", "1/20", "9", "12"] {
        let mut values = vec![(x, parse(ctx, point))];
        for &(name, value) in letters {
            values.push((parse(ctx, name), parse(ctx, value)));
        }
        let at = |e| ctx.substitute(e, &values, Default::default());
        let value = at(back).and_then(|derivative| {
            let delta = ctx.add(derivative, ctx.multiply(parse(ctx, "-1"), at(f)?)?)?;
            evaluate_closed(ctx, delta, 44)
        });
        let agrees = match value {
            Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => continue,
            Err(error) => return Err(error),
            Ok(ClosedEvaluation::Real(RealComponent::Exact(q))) => q.is_zero(),
            Ok(ClosedEvaluation::Real(RealComponent::Enclosed(b))) => b.contains_zero(),
            Ok(_) => false,
        };
        assert!(agrees, "{input} at {point}: {}", text(ctx, answer));
        compared += 1;
    }
    assert!(compared >= 2, "{input}: {}", text(ctx, answer));
    Ok(())
}

fn elementary(input: &str) {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let answer = over_tower(ctx, input)?;
        let TowerIntegral::Elementary { value, nonzero } = answer else {
            panic!("{input}: {answer:?}");
        };
        assert!(nonzero.is_empty(), "{input}");
        check_derivative(ctx, input, value, &[])
    });
}

/// An exponent `c log(u) + …` bounded beside its logarithm: the equation for
/// the leading coefficient has the solution `u⁻ᶜ`, so the antiderivative can
/// have a higher degree than the integrand shows.
#[test]
#[ignore = "slow: towers of height three and four"]
fn a_logarithm_in_an_exponent_keeps_its_homogeneous_solution() {
    for input in [
        // log(x)/x times the exponential, and the same for other logarithms.
        "(1-1/log(x))/x^2*exp((log(x)^2+1)/log(x))",
        "(1-1/log(x+1))/(x+1)^2*exp((log(x+1)^2+1)/log(x+1))",
        "x*(1-1/log(x))*exp((1-2*log(x)^2)/log(x))",
        "(1-2/log(x)^2)/x^3*exp((2*log(x)^3+1)/log(x)^2)",
        // exp(x)/x times the exponential; in the second, the degree in
        // exp(x) cancels too.
        "(exp(x)-1)/x*exp((exp(x)*log(x)+1)/exp(x))",
        "1/x*exp((exp(x)*(log(x)-x)+1)/exp(x))",
        // exp(-x)/x times the exponential: a pole at exp(x) = 0.
        "(1-exp(-x))/x*exp((exp(x)*log(x)+exp(2*x))/exp(x))",
    ] {
        elementary(input);
    }
}

/// No elementary integral, but one with the named function.
fn with_function(input: &str, function: &str) {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let answer = over_tower(ctx, input)?;
        let TowerIntegral::NotElementary {
            other: Some((value, nonzero)),
            ..
        } = answer
        else {
            panic!("{input}: {answer:?}");
        };
        assert!(nonzero.is_empty(), "{input}");
        assert!(text(ctx, value).contains(function), "{}", text(ctx, value));
        check_derivative(ctx, input, value, &[])
    });
}

/// No elementary integral and none found with other functions. Returns the
/// reason.
fn refused(input: &str) -> String {
    with_plain_ctx(|ctx| match over_tower(ctx, input)? {
        TowerIntegral::NotElementary {
            reason,
            other: None,
            ..
        } => Ok(reason),
        answer => panic!("{input}: {answer:?}"),
    })
}

fn undecided(input: &str) {
    with_plain_ctx(|ctx| {
        let answer = over_tower(ctx, input)?;
        assert!(
            matches!(answer, TowerIntegral::Undecided),
            "{input}: {answer:?}"
        );
        Ok(())
    });
}

const STRONGER: &str = "There is none with error functions";

/// The rate of `exp(arctan(x))` has simple poles only. Its residues are not
/// rational, so it is no logarithmic derivative.
#[test]
#[ignore = "slow: several towers"]
fn rates_with_simple_poles_are_admitted() {
    elementary("(1+x+x^2)/(1+x^2)*exp(arctan(x))");
}

#[test]
#[ignore = "slow: towers of height three with simple poles in a rate"]
fn more_rates_with_simple_poles() {
    elementary("sin(log(x))");
    elementary("cos(log(x))/x");
    assert!(refused("exp(arctan(x))").contains("power 1 of an exponential"));
}

/// `exp(log(x)/2)` is a root of x.
#[test]
fn rates_that_are_logarithmic_derivatives_are_refused() {
    undecided("exp(log(x)/2)");
}

/// `exp(log(x)+x)` is `x*exp(x)`.
#[test]
#[ignore = "slow: a tower of three functions"]
fn a_rate_that_depends_on_an_earlier_one_is_refused() {
    undecided("exp(x)+exp(log(x)+x)");
}

#[test]
#[ignore = "slow: several towers"]
fn exponential_integrals() {
    with_function("exp(x)/(x+1)", "exponential_integral");
    with_function("1/log(x)", "integral");
}

#[test]
#[ignore = "slow: candidates and a parametric equation for each"]
fn more_exponential_integrals() {
    for input in [
        "exp(1/x)",
        "exp(2*x)/x^3",
        "exp(x)/((x+1)*(x-3)^2)",
        "exp(x+1/x)*(x^2-1)/(x*(x^2+1))",
        "x^2/(log(x)+1)",
        "1/(x^2*log(x))",
        "(x+1/x)/log(x)^2",
    ] {
        with_function(input, "integral");
    }
}

#[test]
#[ignore = "slow: candidates and a parametric equation for each"]
fn error_functions() {
    for input in [
        "exp(-x^2-x)",
        "exp(x^2+x)",
        "x^2*exp(-x^2)",
        "exp(-1/x^2)",
        "exp(-x^2)+x*exp(-x^2)",
    ] {
        with_function(input, "error_function");
    }
}

/// One of the two functions needs the other one as well.
#[test]
#[ignore = "slow: candidates and a parametric equation for each"]
fn error_functions_and_exponential_integrals_together() {
    with_function("exp(x^2)*(1+1/x)", "error_function");
    with_function("exp(x^2)*(1+1/x)", "exponential_integral");
}

/// The coupled system for a pole at `t² + 1 = 0`, with a sine and a cosine
/// on the right side for each candidate.
#[test]
#[ignore = "slow: waves through a tangent"]
fn sine_cosine_and_fresnel_integrals() {
    for (input, function) in [
        ("sin(x)/x", "sine_integral"),
        ("cos(x)/(x+1)", "cosine_integral"),
        ("sin(x)^2/x^2", "sine_integral"),
        ("(x*cos(x)-sin(x))/(x^2*(x-4))", "sine_integral"),
        ("cos(x^2+x)", "fresnel_cosine"),
        ("x^2*sin(3*x^2)", "fresnel_cosine"),
    ] {
        with_function(input, function);
    }
}

#[test]
#[ignore = "slow: poles of a logarithm and of an exponential"]
fn polylogarithms() {
    for input in [
        "log(x)/(x-1)",
        "log(x+1)/x",
        "x/(exp(x)+1)",
        "x^2*exp(x)/(exp(x)+1)",
    ] {
        with_function(input, "polylog");
    }
}

#[test]
fn some_integrals_need_other_functions_still() {
    assert!(refused("exp(x^3)").contains(STRONGER));
}

#[test]
#[ignore = "slow: refusals over one exponential or logarithm"]
fn more_integrals_that_need_other_functions() {
    for input in [
        "exp(x^4)/x^2",
        "exp(1/x^3)",
        "x^2*exp(x^4)",
        "1/((1+x)*log(x))",
        "1/(x+log(x))",
    ] {
        assert!(refused(input).contains(STRONGER), "{input}");
    }
}

/// The constants are `±√2`, `1 ± √2`, and `∓2√2`. For the last input the
/// coefficient changes with the power of `x` as well.
#[test]
#[ignore = "slow: conjugate constants"]
fn exponential_integrals_with_conjugate_constants() {
    for input in [
        "exp(x)/(x^2-2)",
        "x*exp(x)/(x^2-2*x-1)",
        "1/(log(x)^2-2)",
        "1/(x^3*(log(x)^2-2))",
    ] {
        with_function(input, "exponential_integral");
    }
}

/// With `±ⅈ`, or with three conjugates, there is an integral, which is not
/// written. So the stronger claim must not be made.
#[test]
#[ignore = "slow: conjugate constants"]
fn unwritten_constants_make_no_stronger_claim() {
    for input in ["exp(x)/(x^2+1)", "exp(x)/(x^3-2)", "1/(log(x)^2+1)"] {
        assert!(!refused(input).contains(STRONGER), "{input}");
    }
}

/// `-x^2-1/x^2` is `-(x-1/x)^2-2` and `-(x+1/x)^2+2`, and the integral needs
/// both error functions.
#[test]
#[ignore = "slow: candidates and a parametric equation for each"]
fn two_error_functions_for_one_exponential() {
    with_function("exp(-x^2-1/x^2)", "error_function");
}

/// With `s = sqrt(2)`, the integral is `sqrt(pi)/4` times
/// `exp(2*s)*erf(x+s/x) + exp(-2*s)*erf(x-s/x)`. It is not found, so the
/// stronger claim must not be made.
#[test]
#[ignore = "slow: several towers"]
fn conjugate_error_functions_make_no_stronger_claim() {
    for input in ["exp(-x^2-2/x^2)", "exp(-x^2-2/x^2)/x^2"] {
        assert!(!refused(input).contains(STRONGER), "{input}");
    }
}

/// `log(x^2)` is a multiple of `log(x)`, and `Ei(log(x^2)/2)` could occur.
#[test]
#[ignore = "slow: the logarithm of a power"]
fn a_logarithm_of_a_power_makes_no_stronger_claim() {
    assert!(!refused("1/log(x^2)").contains(STRONGER));
}

#[test]
#[ignore = "slow: letters in the coefficients"]
fn letters_give_conditions_on_an_answer() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("a", "Reals")]);
        let input = "x*exp(a*x)/(1+a*x)^2";
        let answer = over_tower(ctx, input)?;
        let TowerIntegral::Elementary { value, nonzero } = answer else {
            panic!("{answer:?}");
        };
        assert_eq!(nonzero, [parse(ctx, "a")]);
        check_derivative(ctx, input, value, &[("a", "3/2")])
    });
}

#[test]
#[ignore = "slow: letters in the coefficients"]
fn letters_with_other_functions() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("a", "Reals")]);
        // Ei(a*x) is undefined at a = 0, where exp(a*x)/x is 1/x.
        for (input, conditions) in [
            ("exp(-a*x^2)", 1),
            ("1/(log(x)+a)", 0),
            ("exp(a*x)/x", 1),
            ("cos(a*x)/x", 1),
        ] {
            let answer = over_tower(ctx, input)?;
            let TowerIntegral::NotElementary {
                other: Some((value, nonzero)),
                ..
            } = answer
            else {
                panic!("{input}: {answer:?}");
            };
            assert_eq!(nonzero.len(), conditions, "{input}");
            check_derivative(ctx, input, value, &[("a", "3/2")])?;
        }
        Ok(())
    });
}

/// At `a = 0` the integrand is 0, but `exp(a*x) - 1` vanishes, and the monic
/// argument of the logarithm is `exp(x^2) + 1/(exp(a*x) - 1)`.
#[test]
#[ignore = "slow: letters in the coefficients"]
fn no_answer_loses_a_value_where_a_generator_is_constant() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("a", "Reals")]);
        let input = "((a+2*x)*exp(a*x)-2*x)*exp(x^2)/((exp(a*x)-1)*exp(x^2)+1)";
        let answer = over_tower(ctx, input)?;
        assert!(matches!(answer, TowerIntegral::Undecided), "{answer:?}");
        Ok(())
    });
}

/// The residues `±sqrt(a)` become one at `a = 0`, and the formula with
/// arctangents divides by `sqrt(-a)`.
#[test]
#[ignore = "slow: letters in the coefficients"]
fn a_pair_of_residues_needs_its_discriminant() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("a", "Reals")]);
        let input = "2*a*exp(x)/(a-exp(2*x))";
        let answer = over_tower(ctx, input)?;
        let TowerIntegral::Elementary { value, nonzero } = answer else {
            panic!("{answer:?}");
        };
        assert!(nonzero.contains(&parse(ctx, "a")), "{nonzero:?}");
        check_derivative(ctx, input, value, &[("a", "-3/2")])
    });
}

/// A proof with letters names where it does not hold.
#[test]
#[ignore = "slow: letters in the coefficients"]
fn letters_give_exceptions_to_a_proof() {
    with_plain_ctx(|ctx| {
        let answer = over_tower(ctx, "exp(a*x^3)")?;
        let TowerIntegral::NotElementary {
            reason,
            exceptions,
            other: None,
        } = answer
        else {
            panic!("{answer:?}");
        };
        assert!(reason.contains("algebraically independent values of a"));
        assert!(reason.contains("a = 0"), "{reason}");
        assert!(exceptions.zeros.contains(&vec![parse(ctx, "a")]));
        Ok(())
    });
}

/// `x^a*exp(x)` is elementary for each natural number `a`, and for no other
/// value.
#[test]
#[ignore = "slow: letters in the coefficients"]
fn letters_can_have_infinitely_many_exceptions() {
    with_plain_ctx(|ctx| {
        let answer = over_tower(ctx, "exp(x+a*log(x))")?;
        let TowerIntegral::NotElementary {
            reason, exceptions, ..
        } = answer
        else {
            panic!("{answer:?}");
        };
        assert!(exceptions.arithmetic);
        assert!(reason.contains("becomes an integer"), "{reason}");
        Ok(())
    });
}
