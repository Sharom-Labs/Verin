use cedar_kernel::*;

use crate::support::*;

fn x_over_x(ctx: &Ctx<'_>) -> Result<(Expr, Expr), Error> {
    let x = sym(ctx, "x");
    let inverse = ctx.power(x, int(ctx, -1))?;
    Ok((x, ctx.multiply(x, inverse)?))
}

#[test]
#[ignore = "kernel not implemented yet"]
fn cancellation_keeps_the_lost_condition_as_a_guard() {
    with_ctx(|ctx| {
        let (x, q) = x_over_x(ctx)?;
        let NodeView::Guarded { value, conditions } = ctx.view(q)? else { panic!("expected a guard") };
        assert_eq!(value, int(ctx, 1));
        let expected = ctx.construct_builtin(BuiltinFunction::NotEqual, &[x, int(ctx, 0)])?;
        assert_eq!(conditions, &[expected]);
        Ok(())
    });
}

#[test]
#[ignore = "kernel not implemented yet"]
fn guards_float_up_through_construction() {
    with_ctx(|ctx| {
        let (_, q) = x_over_x(ctx)?;
        let y = sym(ctx, "y");
        let sum = ctx.add(q, y)?;
        let NodeView::Guarded { value, conditions } = ctx.view(sum)? else { panic!("expected a guard") };
        assert_eq!(value, ctx.add(int(ctx, 1), y)?);
        assert_eq!(conditions.len(), 1);
        // The same condition twice is kept once.
        let twice = ctx.add(sum, q)?;
        let NodeView::Guarded { conditions, .. } = ctx.view(twice)? else { panic!("expected a guard") };
        assert_eq!(conditions.len(), 1);
        Ok(())
    });
}
