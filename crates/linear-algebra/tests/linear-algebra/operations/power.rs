use crate::engine::*;

use crate::support::*;

#[test]
fn powers_multiply_out_and_zero_gives_the_identity() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2], &[3, 4]]);
        assert_eq!(text(ctx, power(ctx, a, 3)?), "matrix((37, 54), (81, 118))");
        assert_eq!(text(ctx, power(ctx, a, 1)?), "matrix((1, 2), (3, 4))");
        assert_eq!(text(ctx, power(ctx, a, 0)?), "matrix((1, 0), (0, 1))");
        let nilpotent = integers(ctx, &[&[0, 1], &[0, 0]]);
        assert_eq!(
            text(ctx, power(ctx, nilpotent, 2)?),
            "matrix((0, 0), (0, 0))"
        );
        Ok(())
    });
}

#[test]
fn symbolic_powers_are_expanded() {
    with_ctx(|ctx| {
        let s = matrix(ctx, &[&["x", "1"], &["1/2", "x"]]);
        assert_eq!(
            text(ctx, power(ctx, s, 3)?),
            "matrix((x³ + 3·x/2, 3·x² + 1/2), (3·x²/2 + 1/4, x³ + 3·x/2))"
        );
        Ok(())
    });
}

#[test]
fn negative_powers_invert_and_carry_the_determinant_guard() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2], &[3, 4]]);
        assert_eq!(
            text(ctx, power(ctx, a, -2)?),
            "matrix((11/2, -5/2), (-15/4, 7/4))"
        );
        let s = matrix(ctx, &[&["a", "b"], &["c", "d"]]);
        assert!(text(ctx, power(ctx, s, -2)?).ends_with("  (-b·c + a·d ≠ 0)"));
        let singular = integers(ctx, &[&[1, 2], &[2, 4]]);
        assert_eq!(
            kind(power(ctx, singular, -1).unwrap_err()),
            ErrorKind::SingularMatrix
        );
        Ok(())
    });
}

#[test]
fn large_coefficients_are_exact() {
    with_ctx(|ctx| {
        // [[1, 1], [1, 0]]^k holds Fibonacci numbers: F(101) and F(100).
        let fibonacci = integers(ctx, &[&[1, 1], &[1, 0]]);
        let result = text(ctx, power(ctx, fibonacci, 100)?);
        assert!(result.starts_with("matrix((573147844013817084101, 354224848179261915075)"));

        // (-1 + i)^8 = 16. The 129th power has a negative real component.
        let gaussian = matrix(ctx, &[&["-1 + I"]]);
        let expected = matrix(ctx, &[&["-18446744073709551616 + 18446744073709551616*I"]]);
        assert_eq!(text(ctx, power(ctx, gaussian, 129)?), text(ctx, expected));
        Ok(())
    });
}

#[test]
fn powers_need_a_square_matrix() {
    with_ctx(|ctx| {
        let wide = integers(ctx, &[&[1, 2, 3]]);
        assert_eq!(
            kind(power(ctx, wide, 2).unwrap_err()),
            ErrorKind::ShapeMismatch
        );
        Ok(())
    });
}

#[test]
fn powers_that_erase_original_poles_do_not_fill_them() {
    with_ctx(|ctx| {
        let input = matrix(ctx, &[&["1/x"]]);
        let x = parse(ctx, "x");
        for (exponent, expected) in [(-2, 4), (-3, 8), (0, 1)] {
            let value = power(ctx, input, exponent)?;
            let at = |n| {
                ctx.force(ctx.substitute_exact(
                    value,
                    &[(x, ctx.integer(Integer::from_i64(n))?)],
                    SubstituteExactOptions::default(),
                )?)
            };
            assert_eq!(at(2)?, integers(ctx, &[&[expected]]));
            assert!(matches!(
                kind(at(0).unwrap_err()),
                ErrorKind::Undefined { .. }
            ));
        }
        Ok(())
    });
}

#[test]
fn a_positive_power_that_erases_a_logarithm_keeps_its_source_domain() {
    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        let zero = integers(ctx, &[&[0, 0], &[0, 0]]);
        for input in [
            matrix(ctx, &[&["0", "log(x)"], &["0", "0"]]),
            matrix(ctx, &[&["log(x)", "-log(x)"], &["log(x)", "-log(x)"]]),
        ] {
            for exponent in [2, 3] {
                let value = power(ctx, input, exponent)?;
                let at = |n| {
                    ctx.force(ctx.substitute_exact(
                        value,
                        &[(x, ctx.integer(Integer::from_i64(n))?)],
                        SubstituteExactOptions::default(),
                    )?)
                };
                assert_eq!(at(2)?, zero);
                assert!(matches!(
                    kind(at(0).unwrap_err()),
                    ErrorKind::Undefined { .. }
                ));
            }
        }
        Ok(())
    });
}
