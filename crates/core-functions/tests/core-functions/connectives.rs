//! Conditions on the operands of `And`, `Or`, and `Implies`, which read
//! their operands from the left and stop at one that decides the value.

use super::*;
use BuiltinFunction as F;

/// `first`, `second`, and the condition `y ≠ 0`.
fn parts(ctx: &Ctx<'_>) -> Result<(Expr, Expr, Expr), Error> {
    let (x, y, zero) = (symbol(ctx, "x"), symbol(ctx, "y"), integer(ctx, 0));
    Ok((
        ctx.construct_builtin(F::Greater, &[x, zero])?,
        ctx.construct_builtin(F::Less, &[x, integer(ctx, 3)])?,
        ctx.construct_builtin(F::NotEqual, &[y, zero])?,
    ))
}

#[test]
fn a_condition_of_the_first_operand_is_one_of_the_whole() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let (first, second, condition) = parts(ctx)?;
        for connective in [F::And, F::Or, F::Implies] {
            let plain = ctx.construct_builtin(connective, &[first, second])?;
            let built =
                ctx.construct_builtin(connective, &[ctx.guarded(first, &[condition])?, second])?;
            assert_eq!(built, ctx.guarded(plain, &[condition])?);
        }
        Ok(())
    });
}

#[test]
fn a_condition_of_a_later_operand_stays_on_it() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let (first, second, condition) = parts(ctx)?;
        let later = ctx.guarded(second, &[condition])?;
        for connective in [F::And, F::Or, F::Implies] {
            let built = ctx.construct_builtin(connective, &[first, later])?;
            assert_eq!(arguments(ctx, built, connective), [first, later]);
        }
        Ok(())
    });
}

#[test]
fn a_nested_call_with_a_condition_is_flattened_the_same_either_way() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let (first, second, condition) = parts(ctx)?;
        let third = ctx.construct_builtin(F::Equal, &[symbol(ctx, "z"), integer(ctx, 1)])?;
        let later = ctx.guarded(second, &[condition])?;
        for connective in [F::And, F::Or] {
            let call = |operands: &[Expr]| ctx.construct_builtin(connective, operands);
            let left = call(&[call(&[first, later])?, third])?;
            let right = call(&[first, call(&[later, third])?])?;
            assert_eq!(left, right);
            assert_eq!(arguments(ctx, left, connective), [first, later, third]);
        }
        Ok(())
    });
}

#[test]
fn a_piecewise_value_is_defined_where_its_test_stops_early() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let (x, y) = (ctx.slot(0)?, ctx.slot(1)?);
        let (zero, one, two) = (integer(ctx, 0), integer(ctx, 1), integer(ctx, 2));
        let first = ctx.construct_builtin(F::Greater, &[x, zero])?;
        let second = ctx.construct_builtin(F::Less, &[x, integer(ctx, 3)])?;
        let condition = ctx.construct_builtin(F::NotEqual, &[y, zero])?;
        let test = ctx.construct_builtin(F::And, &[first, ctx.guarded(second, &[condition])?])?;
        let truth = ctx.construct_builtin(F::True, &[])?;
        let value = ctx.construct_builtin(F::Piecewise, &[one, test, two, truth])?;
        let value = ctx.lambda(2, value)?;
        let at = |a, b| ctx.apply(value, &[a, b]);
        assert_eq!(at(integer(ctx, -1), zero)?, two);
        assert_eq!(at(one, one)?, one);
        assert!(matches!(
            at(one, zero),
            Err(error) if matches!(error.kind, ErrorKind::Undefined { .. })
        ));
        Ok(())
    });
}

#[test]
fn an_operand_after_an_empty_call_is_the_first() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let (_, second, condition) = parts(ctx)?;
        let guarded = ctx.guarded(second, &[condition])?;
        for connective in [F::And, F::Or] {
            let empty = ctx.construct_builtin(connective, &[])?;
            assert_eq!(
                ctx.construct_builtin(connective, &[empty, guarded])?,
                ctx.construct_builtin(connective, &[guarded])?
            );
        }
        Ok(())
    });
}

#[test]
fn a_later_operand_need_not_be_defined_where_the_whole_is() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let (x, zero) = (symbol(ctx, "x"), integer(ctx, 0));
        let reciprocal = ctx.power(x, integer(ctx, -1))?;
        let vanishes = ctx.construct_builtin(F::Equal, &[x, zero])?;
        let partial = ctx.construct_builtin(F::NotEqual, &[reciprocal, integer(ctx, 2)])?;
        let with = |operands: &[Expr]| {
            let whole = ctx.construct_builtin(F::Or, operands)?;
            verin_core_functions::defined_with(ctx, &[reciprocal], &[whole])
        };
        assert!(with(&[partial, vanishes])?);
        // True at `x = 0`, where the second operand has no value.
        assert!(!with(&[vanishes, partial])?);
        Ok(())
    });
}

#[test]
fn a_branch_is_kept_where_its_test_may_be_undefined_before_it_is_false() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let (first, second, condition) = parts(ctx)?;
        let constant = |f| ctx.construct_builtin(f, &[]);
        let (one, two) = (integer(ctx, 1), integer(ctx, 2));
        let later = ctx.guarded(second, &[condition])?;
        let value = |operands: &[Expr]| {
            let test = ctx.construct_builtin(F::And, operands)?;
            ctx.construct_builtin(F::Piecewise, &[one, test, two, constant(F::True)?])
        };
        assert_eq!(value(&[first, second, constant(F::False)?])?, two);
        // With `x > 0` and `y = 0`, the condition of the second operand fails.
        assert_ne!(value(&[first, later, constant(F::False)?])?, two);
        Ok(())
    });
}

#[test]
fn a_test_decided_before_an_undefined_operand_decides_its_branch() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let (one, two, zero) = (integer(ctx, 1), integer(ctx, 2), integer(ctx, 0));
        let same = ctx.construct_builtin(F::Equal, &[zero, zero])?;
        let differ = ctx.construct_builtin(F::NotEqual, &[zero, zero])?;
        let reciprocal = ctx.power(symbol(ctx, "y"), integer(ctx, -1))?;
        let partial = ctx.construct_builtin(F::Greater, &[reciprocal, two])?;
        let truth = ctx.construct_builtin(F::True, &[])?;
        let value = |connective, operands: &[Expr]| {
            let test = ctx.construct_builtin(connective, operands)?;
            ctx.construct_builtin(F::Piecewise, &[one, test, two, truth])
        };
        assert_eq!(value(F::And, &[differ, partial])?, two);
        assert_eq!(value(F::Or, &[same, partial])?, one);
        assert_eq!(value(F::Implies, &[differ, partial])?, one);
        // At `y = 0` these tests have no value, or are still open there.
        assert_ne!(value(F::And, &[partial, differ])?, two);
        assert_ne!(value(F::Or, &[partial, same])?, one);
        assert_ne!(value(F::And, &[same, partial, differ])?, two);
        Ok(())
    });
}
