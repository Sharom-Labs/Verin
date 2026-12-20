//! Ring readers may erase opaque entries, but must not enlarge the domain.

use crate::support::*;
use verin_api::{
    AlgebraOperations, IntegrateMethod, IntegrateOptions, IntegrationOperations,
    LinearAlgebraOperations,
};
use verin_kernel::*;

fn defined(ctx: &Ctx<'_>, e: Expr, at: &[(Expr, Expr)]) -> Result<bool, Error> {
    match verin_rewriting::substitute(ctx, e, at) {
        Ok(_) => Ok(true),
        Err(Error {
            kind: ErrorKind::Undefined { .. },
            ..
        }) => Ok(false),
        Err(error) => Err(error),
    }
}

fn check(
    ctx: &Ctx<'_>,
    input: Expr,
    result: Expr,
    points: &[Vec<(Expr, Expr)>],
) -> Result<(), Error> {
    let result = ctx.force(result)?;
    let (mut defined_control, mut singular_control) = (false, false);
    for at in points {
        let source = defined(ctx, input, at)?;
        let output = defined(ctx, result, at)?;
        assert!(!output || source, "the output acquired a value at {at:?}");
        defined_control |= source && output;
        singular_control |= !source;
    }
    assert!(
        defined_control && singular_control,
        "exercise both sides of the domain"
    );
    Ok(())
}

#[test]
fn expansion_cannot_fill_generator_poles() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        for k in [-2, 0, 1] {
            let inv = ctx.power(ctx.add(y, int(ctx, -k))?, int(ctx, -1))?;
            let expanded_away = ctx.add(
                ctx.multiply(ctx.add(x, int(ctx, 1))?, inv)?,
                ctx.add(
                    ctx.multiply(int(ctx, -1), ctx.multiply(x, inv)?)?,
                    ctx.multiply(int(ctx, -1), inv)?,
                )?,
            )?;
            let points = [k, k + 1].map(|point| vec![(y, int(ctx, point))]);
            check(
                ctx,
                expanded_away,
                ctx.expand(expanded_away, Default::default())?,
                &points,
            )?;
        }
        Ok(())
    });
}

#[test]
fn determinant_cannot_fill_entry_poles() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        for k in [-2, 0, 1] {
            let log = ctx.construct_builtin(BuiltinFunction::Log, &[ctx.add(x, int(ctx, -k))?])?;
            let (zero, one) = (int(ctx, 0), int(ctx, 1));
            let input = ctx.matrix(&[vec![one, log], vec![zero, one]], Default::default())?;
            let points = [k, k + 1].map(|point| vec![(x, int(ctx, point))]);
            check(
                ctx,
                input,
                ctx.determinant(input, Default::default())?,
                &points,
            )?;
        }
        Ok(())
    });
}

#[test]
fn inverse_cannot_fill_entry_poles() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        for k in [-2, 0, 1] {
            let inv = ctx.power(ctx.add(x, int(ctx, -k))?, int(ctx, -1))?;
            let input = ctx.matrix(&[vec![inv]], Default::default())?;
            let points = [k, k + 1].map(|point| vec![(x, int(ctx, point))]);
            check(ctx, input, ctx.inverse(input, Default::default())?, &points)?;
        }
        Ok(())
    });
}

#[test]
fn hermite_cannot_fill_cancelled_poles() {
    with_ctx(|ctx| {
        let (a, x) = (member(ctx, "a", "Reals"), member(ctx, "x", "Reals"));
        let (zero, one, minus_one) = (int(ctx, 0), int(ctx, 1), int(ctx, -1));
        let two = int(ctx, 2);
        let ax = ctx.multiply(a, x)?;
        let input = ctx.multiply(
            ctx.add(ctx.multiply(ax, x)?, ax)?,
            ctx.power(ctx.add(ax, a)?, minus_one)?,
        )?;
        let output = ctx.integrate(
            input,
            x,
            IntegrateOptions {
                method: IntegrateMethod::Hermite,
                ..Default::default()
            },
        )?;
        let points =
            [(zero, two), (one, minus_one), (one, two)].map(|(ap, xp)| vec![(a, ap), (x, xp)]);
        check(ctx, input, output, &points)
    });
}
