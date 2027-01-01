//! A derivative rule needs the analytic domain of a special function; a
//! term that the derivative drops needs only its value.

use crate::engine::*;

use crate::support::*;

fn series(ctx: &Ctx<'_>, z: &str, upper: &[&str], lower: &[&str]) -> Expr {
    let tuple = |parts: &[&str]| {
        let parts: Vec<Expr> = parts.iter().map(|p| parse(ctx, p)).collect();
        ctx.construct_builtin(BuiltinFunction::Tuple, &parts)
            .unwrap()
    };
    let function = ctx.registry().function("hypergeometric").unwrap();
    ctx.construct(function, &[parse(ctx, z), tuple(upper), tuple(lower)])
        .unwrap()
}

#[test]
fn a_polynomial_with_a_nonpositive_lower_parameter_has_a_derivative() {
    with_ctx(|ctx| {
        // 1 + z.
        let e = series(ctx, "z", &["-1"], &["-1"]);
        let result = derivative_of(ctx, e, "z", 1)?;
        assert!(!matches!(ctx.view(result)?, NodeView::Guarded { .. }));
        Ok(())
    });
}
