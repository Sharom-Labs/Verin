//! The `substitute_back` checker of `lift_repeated`.

use cedar_api::{LinearAlgebraOperations, MatrixOptions};
use cedar_kernel::*;

use super::is_refuted;
use crate::support::*;

fn fresh(ctx: &Ctx<'_>, index: u32) -> Expr {
    ctx.fresh_symbol(index, SymbolOptions::default()).unwrap()
}

/// `name(argument)`, an undefined function applied.
fn call(ctx: &Ctx<'_>, name: &str, arguments: &[Expr]) -> Expr {
    ctx.apply(symbol(ctx, name), arguments).unwrap()
}

fn checked(ctx: &Ctx<'_>, input: Expr, output: &[Expr]) -> Result<EvidenceLevel, Error> {
    let checker = ctx
        .registry()
        .checkers(ctx.operation("lift_repeated").unwrap())[0];
    let output = Value::List(output.iter().map(|&e| Value::Expr(e)).collect());
    checker(ctx, &[Value::Expr(input)], &output)
}

#[test]
fn definitions_that_give_the_input_back_are_proved() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let sum = ctx.add(x, y)?;
        let input = ctx.multiply(call(ctx, "f", &[sum]), call(ctx, "g", &[sum]))?;
        let s = fresh(ctx, 0);
        let reduced = ctx.multiply(call(ctx, "f", &[s]), call(ctx, "g", &[s]))?;
        assert_eq!(
            checked(ctx, input, &[reduced, s, sum])?,
            EvidenceLevel::CedarProved
        );
        // Nothing lifted: the expression itself.
        assert_eq!(checked(ctx, input, &[input])?, EvidenceLevel::CedarProved);
        Ok(())
    });
}

#[test]
fn a_wrong_value_or_a_later_symbol_is_refuted() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let input = call(ctx, "f", &[ctx.add(x, y)?]);
        let (s0, s1) = (fresh(ctx, 0), fresh(ctx, 1));
        let wrong = checked(ctx, input, &[call(ctx, "f", &[s0]), s0, ctx.add(x, x)?]);
        assert!(is_refuted(wrong));
        // s0 uses s1, defined only after it.
        let out_of_order = checked(
            ctx,
            input,
            &[call(ctx, "f", &[s0]), s0, ctx.add(x, s1)?, s1, y],
        );
        assert!(is_refuted(out_of_order));
        // Even an unused definition must depend only on earlier definitions.
        let unused = checked(ctx, input, &[input, s0, s1, s1, y]);
        assert!(is_refuted(unused));

        Ok(())
    });
}

#[test]
fn substitution_reorders_sums_but_not_function_arguments() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let s = fresh(ctx, 0);
        let t = fresh(ctx, 1);
        let input = call(ctx, "f", &[ctx.add(x, y)?, y]);
        let reduced = call(ctx, "f", &[ctx.add(s, t)?, s]);
        assert_eq!(
            checked(ctx, input, &[reduced, s, y, t, x])?,
            EvidenceLevel::CedarProved
        );
        let wrong = call(ctx, "f", &[s, ctx.add(s, t)?]);
        assert!(is_refuted(checked(ctx, input, &[wrong, s, y, t, x])));
        Ok(())
    });
}

#[test]
fn matrix_product_factors_are_ordered() {
    with_ctx(|ctx| {
        let (zero, one) = (int(ctx, 0), int(ctx, 1));
        let a = ctx.matrix(
            &[vec![zero, one], vec![zero, zero]],
            MatrixOptions::default(),
        )?;
        let b = ctx.matrix(
            &[vec![zero, zero], vec![one, zero]],
            MatrixOptions::default(),
        )?;
        let input = ctx.multiply(a, b)?;
        let reversed = ctx.multiply(b, a)?;
        assert!(is_refuted(checked(ctx, input, &[reversed])));
        Ok(())
    });
}

#[test]
fn shared_parts_of_flat_sums_substitute_back() {
    with_ctx(|ctx| {
        let (a, b, c, d) = (
            symbol(ctx, "a"),
            symbol(ctx, "b"),
            symbol(ctx, "c"),
            symbol(ctx, "d"),
        );
        let part = ctx.add(a, b)?;
        let input = ctx.construct_builtin(
            BuiltinFunction::Tuple,
            &[ctx.add(part, c)?, ctx.add(part, d)?],
        )?;
        let s = fresh(ctx, 0);
        let reduced =
            ctx.construct_builtin(BuiltinFunction::Tuple, &[ctx.add(s, c)?, ctx.add(s, d)?])?;
        assert_eq!(
            checked(ctx, input, &[reduced, s, part])?,
            EvidenceLevel::CedarProved
        );
        Ok(())
    });
}

#[test]
fn only_distinct_fresh_symbols_may_be_defined() {
    with_ctx(|ctx| {
        let (x, y, z) = (symbol(ctx, "x"), symbol(ctx, "y"), symbol(ctx, "z"));
        let sum = ctx.add(x, y)?;
        let input = call(ctx, "f", &[sum]);
        let named = checked(ctx, input, &[call(ctx, "f", &[z]), z, sum])?;
        assert_eq!(named, EvidenceLevel::Failed);
        let s = fresh(ctx, 0);
        let twice = checked(ctx, input, &[call(ctx, "f", &[s]), s, sum, s, sum])?;
        assert_eq!(twice, EvidenceLevel::Failed);
        Ok(())
    });
}
