use verin::*;

use crate::support::{integer, symbol, with_ctx};

fn line(ctx: &Ctx<'_>, e: Expr) -> Result<String, Error> {
    ctx.to_text(e, ToTextOptions::default())
}

fn code(ctx: &Ctx<'_>, e: Expr) -> Result<String, Error> {
    ctx.to_text(
        e,
        ToTextOptions {
            form: Some(ToTextForm::Code),
            ..Default::default()
        },
    )
}

/// `x/x` is `x * x**-1`.
fn divide(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    let minus_one = integer(ctx, -1)?;
    let reciprocal = ctx.power(b, minus_one)?;
    ctx.multiply(a, reciprocal)
}

#[test]
fn x_over_x_is_one_where_x_is_nonzero() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x")?;
        let quotient = divide(ctx, x, x)?;
        assert_eq!(line(ctx, quotient)?, "1  (x ≠ 0)");
        assert_eq!(code(ctx, quotient)?, "Integer(1).assume(x.not_equal_to(0))");
        Ok(())
    });
}

#[test]
fn hold_leaves_a_piece_uncombined() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x")?;
        let value = ctx.add(ctx.hold(x, HoldOptions::default())?, x)?;
        assert_ne!(value, ctx.add(x, x)?);
        assert_eq!(value, ctx.parse("hold(x) + x", ParseOptions::default())?);
        Ok(())
    });
}

#[test]
fn simplify_returns_its_input_for_now() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x")?;
        let sum = ctx.add(x, integer(ctx, 1)?)?;
        assert_eq!(ctx.simplify(sum, SimplifyOptions::default())?, sum);
        Ok(())
    });
}

#[test]
fn equal_to_builds_the_equal_condition() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x")?;
        let condition = ctx.equal_to(x, integer(ctx, 2)?, EqualToOptions::default())?;
        assert_eq!(line(ctx, condition)?, "x = 2");
        assert_eq!(code(ctx, condition)?, "x.equal_to(2)");
        Ok(())
    });
}

#[test]
fn sums_products_and_powers_print_in_both_forms() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x")?;
        let y = symbol(ctx, "y")?;
        let two = integer(ctx, 2)?;
        let minus_three = integer(ctx, -3)?;
        let square = ctx.power(x, two)?;
        let term = ctx.multiply(minus_three, y)?;
        let sum = ctx.add(square, term)?;
        assert_eq!(line(ctx, sum)?, "x² - 3·y");
        assert_eq!(code(ctx, sum)?, "x**2 - 3*y");
        let half_x = divide(ctx, x, two)?;
        assert_eq!(line(ctx, half_x)?, "x/2");
        let reciprocal = divide(ctx, integer(ctx, 1)?, ctx.add(x, y)?)?;
        assert_eq!(code(ctx, reciprocal)?, "1/(x + y)");
        Ok(())
    });
}

#[test]
fn a_counterexample_does_not_discard_a_parameter_region() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x")?;
        let nz = ctx.not_equal_to(x, integer(ctx, 0)?, Default::default())?;
        assert_eq!(ctx.always(nz, Default::default())?, Truth::False);
        assert_eq!(ctx.sometimes(nz, Default::default())?, Truth::True);
        // Integration must split on a symbolic slope, not treat it as zero.
        assert_eq!(verin_rewriting::decide_condition(ctx, nz)?, Truth::Unknown);
        Ok(())
    });
}

#[test]
fn a_limit_that_found_no_method_can_be_inspected() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x")?;
        let e = ctx.parse("exp(a*x)", Default::default())?;
        let to = ctx.parse("∞", Default::default())?;
        let result = ctx.limit(
            e,
            x,
            LimitOptions {
                to: Some(to),
                ..Default::default()
            },
        )?;
        let parts = ctx.incomplete_parts(result, Default::default())?;
        let [entry] = parts.as_slice() else {
            panic!("expected exactly one incomplete part")
        };
        assert_eq!(entry.part, result);
        assert_eq!(entry.reason, "no_method");
        assert!(
            ctx.describe(result, Default::default())?
                .contains(&entry.hint)
        );
        Ok(())
    });
}

#[test]
fn resource_exhaustion_preserves_typed_incomplete_results() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x")?;
        let expression = ctx.power(x, integer(ctx, 2)?)?;
        let budget = CallBudget {
            time: Some(std::time::Duration::ZERO),
            ..CallBudget::default()
        };
        let derivative = ctx.derivative(
            expression,
            x,
            DerivativeOptions {
                budget,
                ..DerivativeOptions::default()
            },
        )?;
        assert!(!ctx.is_complete(derivative, Default::default())?);
        assert_eq!(
            ctx.incomplete_parts(derivative, Default::default())?[0].reason,
            "time_limit"
        );
        assert_eq!(
            ctx.derivative(expression, x, Default::default())?,
            ctx.multiply(integer(ctx, 2)?, x)?
        );

        let error = ctx
            .free_symbols(divide(ctx, x, x)?, FreeSymbolsOptions { budget })
            .unwrap_err();
        let ErrorKind::Incomplete { expression, parts } = error.kind else {
            panic!("expected an incomplete call, got {error:?}");
        };
        assert_eq!(ctx.incomplete_parts(expression, Default::default())?, parts);

        let condition = ctx.equal_to(x, x, Default::default())?;
        let truth = ctx.always(condition, AlwaysOptions { budget })?;
        assert!(!truth.is_complete());
        assert_eq!(truth.incomplete_parts(ctx)?[0].reason, "time_limit");
        assert_eq!(ctx.always(condition, Default::default())?, Truth::True);
        Ok(())
    });
}
