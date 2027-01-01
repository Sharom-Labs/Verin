use verin_kernel::ErrorKind;

use super::is_not_polynomial;
use crate::support::*;

fn gcd_of(left: &str, right: &str) -> String {
    with_ctx(|ctx| {
        let (a, b) = (parse(ctx, left), parse(ctx, right));
        Ok(text(ctx, gcd(ctx, a, b)?))
    })
}

#[test]
fn univariate_gcds_keep_the_integer_content() {
    assert_eq!(gcd_of("2*x+2", "4*x**2-4"), "2·x + 2");
    assert_eq!(gcd_of("x**2-1", "x**2+2*x+1"), "x + 1");
}

#[test]
fn rational_contents_take_numerator_gcd_over_denominator_lcm() {
    assert_eq!(gcd_of("x/2", "x/3"), "x/6");
}

#[test]
fn multivariate_gcds() {
    assert_eq!(gcd_of("x**2*y+x*y", "x*y**2+y**2"), "x·y + y");
    assert_eq!(gcd_of("x**2-y**2", "x**2+2*x*y+y**2"), "x + y");
}

#[test]
fn factored_inputs_keep_rational_content_and_recover_hidden_common_factors() {
    with_ctx(|ctx| {
        let lhs = parse(ctx, "(1-x-y)*(z^2-1)/2");
        let rhs = parse(ctx, "(1-x-y)*(z^2+2*z+1)/3");
        let expanded = expand(ctx, parse(ctx, "(x*z+y*z+x+y-z-1)/6"))?;
        assert_eq!(gcd(ctx, lhs, rhs)?, expanded);
        assert_eq!(gcd(ctx, rhs, lhs)?, expanded);
        let positive = expand(ctx, parse(ctx, "(x*z^2+y*z^2-x-y-z^2+1)/2"))?;
        assert_eq!(gcd(ctx, lhs, lhs)?, positive);
        let zero = parse(ctx, "(1-x-y)*(z^2-1-(z-1)*(z+1))");
        assert_eq!(gcd(ctx, zero, lhs)?, positive);
        assert_eq!(gcd(ctx, zero, zero)?, parse(ctx, "0"));
        Ok(())
    });
}

#[test]
fn coprime_polynomials_have_gcd_one() {
    assert_eq!(gcd_of("x+1", "x+2"), "1");
    assert_eq!(gcd_of("x", "y"), "1");
}

#[test]
fn zero_is_the_identity() {
    assert_eq!(gcd_of("0", "-3*x-3"), "3·x + 3");
    assert_eq!(gcd_of("0", "0"), "0");
}

#[test]
fn rational_functions_are_not_polynomials() {
    with_ctx(|ctx| {
        let (a, b) = (parse(ctx, "1/(x+1)"), parse(ctx, "x"));
        assert!(is_not_polynomial(gcd(ctx, a, b)));
        let a = parse(ctx, "(x+y)/(z+1)");
        let b = parse(ctx, "(x+y)*(x-z)");
        assert!(is_not_polynomial(gcd(ctx, a, b)));
        Ok(())
    });
}

#[test]
fn factored_gcd_keeps_content_and_distinguishes_affine_associates() {
    with_ctx(|ctx| {
        let cases = [
            ("(x-y)^2*(x/2+y/2)^3", "(x-y)^2*(x/3-y/3+1)^2", "(x-y)^2/72"),
            (
                "(x+y)^4*(2*x-2*y)^3/9",
                "(x+y)^4*(3*x+3*y+3)^2/4",
                "(x+y)^4/36",
            ),
            ("(x-y)^2*(x+y)^4", "(x-y)^2*(-x-y)^3", "(x-y)^2*(x+y)^3"),
        ];
        for (left, right, expected) in cases {
            let actual = gcd(ctx, parse(ctx, left), parse(ctx, right))?;
            let expected = parse(ctx, expected);
            assert_eq!(text(ctx, actual), text(ctx, expand(ctx, expected)?));
        }
        Ok(())
    });
}

#[test]
fn gcd_of_high_powers_does_not_require_expanding_coprime_bases() {
    with_ctx(|ctx| {
        let left = parse(ctx, "(x-y)*(x+y+1)^137");
        let right = parse(ctx, "(x-y)*(x+y+2)^149");
        assert_eq!(
            text(ctx, gcd(ctx, left, right)?),
            text(ctx, parse(ctx, "x-y"))
        );
        Ok(())
    });
}

#[test]
fn shifted_nonlinear_cofactors_share_only_their_rational_content() {
    with_ctx(|ctx| {
        let left = parse(ctx, "(x^2-1)*(2*x*y+6)");
        let right = parse(ctx, "(x^2-1)*(2*x*y-12)");
        let expected = parse(ctx, "2*x^2-2");
        assert_eq!(text(ctx, gcd(ctx, left, right)?), text(ctx, expected));
        Ok(())
    });
}

#[test]
fn algebraic_coefficients_contribute_their_exact_relations() {
    with_ctx(|ctx| {
        let quadratic = parse(ctx, "x^2 - 2");
        let linear = parse(ctx, "x - sqrt(2)");
        assert_eq!(gcd(ctx, quadratic, linear)?, linear);
        assert_eq!(gcd(ctx, linear, quadratic)?, linear);
        assert_eq!(gcd(ctx, parse(ctx, "x^2 - 3"), linear)?, parse(ctx, "1"));
        Ok(())
    });
}

#[test]
fn gcd_does_not_treat_composite_radicals_as_independent() {
    with_ctx(|ctx| {
        for (left, right) in [
            ("x^4-2*x^2-1", "x-sqrt(1+sqrt(2))"),
            ("x^2-a-1", "x-sqrt(a+1)"),
        ] {
            let divisor = parse(ctx, right);
            match gcd(ctx, parse(ctx, left), divisor) {
                Ok(value) => assert_eq!(value, divisor),
                Err(error) => assert_eq!(error.kind, ErrorKind::SolutionNotFound),
            }
        }
        Ok(())
    });
}

#[test]
fn gcd_with_radicals_uses_known_coefficient_support() {
    with_ctx(|ctx| {
        for (left, right, expected) in [
            ("sqrt(2)*x", "sqrt(3)*x", "x"),
            ("sqrt(2)*x^513", "x^514", "x^513"),
            ("sqrt(2)*x^2*y", "sqrt(3)*x*y^2+I*x^2*y", "x*y"),
        ] {
            assert_eq!(
                gcd(ctx, parse(ctx, left), parse(ctx, right))?,
                parse(ctx, expected)
            );
        }
        Ok(())
    });
}

#[test]
fn independent_composite_radicals_are_valid_polynomial_generators() {
    with_ctx(|ctx| {
        for (left, right, expected) in [
            ("sqrt(pi)*x", "sqrt(pi)*x^2", "sqrt(pi)*x"),
            ("sqrt(a+1)*y", "y^2", "y"),
            ("sqrt(a+1)*(y^2-1)", "y-1", "y-1"),
            ("sqrt(a*b)*x", "x^2", "x"),
            ("sqrt(sin(a))*x", "x^2", "x"),
            ("x+sqrt(a+1)", "x+sqrt(a+1)", "x+sqrt(a+1)"),
        ] {
            assert_eq!(
                gcd(ctx, parse(ctx, left), parse(ctx, right))?,
                parse(ctx, expected),
                "gcd({left}, {right})",
            );
        }
        let f = parse(ctx, "x^2-a-1+sqrt(a+1)");
        let result = gcd(ctx, f, f)?;
        assert!(result == f || result == parse(ctx, "a+1-x^2-sqrt(a+1)"));
        Ok(())
    });
}

#[test]
fn gcd_does_not_treat_rational_angle_trigonometric_constants_as_independent() {
    with_ctx(|ctx| {
        for (left, right) in [
            ("8*x^3+4*x^2-4*x-1", "x-cos(2*pi/7)"),
            ("8*x^3-6*x+1", "x-cos(2*pi/9)"),
        ] {
            match gcd(ctx, parse(ctx, left), parse(ctx, right)) {
                Ok(value) => assert_eq!(value, parse(ctx, right)),
                Err(error) => assert_eq!(error.kind, ErrorKind::SolutionNotFound),
            }
        }
        Ok(())
    });
}

#[test]
fn a_trivial_gcd_is_undefined_where_an_input_is() {
    with_ctx(|ctx| {
        let result = gcd(ctx, parse(ctx, "log(y)"), parse(ctx, "x"))?;
        assert!(
            matches!(ctx.view(result)?, verin_kernel::NodeView::Guarded { .. }),
            "{}",
            text(ctx, result)
        );
        Ok(())
    });
}
