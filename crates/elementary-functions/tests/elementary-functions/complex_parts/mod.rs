//! The complex-component functions: `abs`, `conjugate`, `real_part`,
//! `imaginary_part`, `sign`, and `phase`.

mod citations;
mod conjugate;
mod enclosure;
mod facts;
mod magnitude;
mod parts;
mod phase;
mod properties;
mod sign;

use super::*;

/// `name(argument)`, constructed through the registry.
pub fn apply(ctx: &Ctx<'_>, name: &str, argument: Expr) -> Result<Expr, Error> {
    ctx.construct(ctx.registry().function(name).unwrap(), &[argument])
}

pub fn abs(ctx: &Ctx<'_>, e: Expr) -> Expr {
    apply(ctx, "abs", e).unwrap()
}

pub fn conjugate(ctx: &Ctx<'_>, e: Expr) -> Expr {
    apply(ctx, "conjugate", e).unwrap()
}

pub fn real_part(ctx: &Ctx<'_>, e: Expr) -> Expr {
    apply(ctx, "real_part", e).unwrap()
}

pub fn imaginary_part(ctx: &Ctx<'_>, e: Expr) -> Expr {
    apply(ctx, "imaginary_part", e).unwrap()
}

pub fn sign(ctx: &Ctx<'_>, e: Expr) -> Expr {
    apply(ctx, "sign", e).unwrap()
}

pub fn phase(ctx: &Ctx<'_>, e: Expr) -> Expr {
    apply(ctx, "phase", e).unwrap()
}

/// `a + b·ⅈ` for small integers.
pub fn gaussian(ctx: &Ctx<'_>, a: i64, b: i64) -> Expr {
    let imaginary = ctx.multiply(int(ctx, b), i(ctx)).unwrap();
    ctx.add(int(ctx, a), imaginary).unwrap()
}

/// Whether `e` is a kept call of `name`.
pub fn is_call(ctx: &Ctx<'_>, e: Expr, name: &str) -> bool {
    matches!(ctx.view(e).unwrap(), NodeView::Call { function, .. }
        if function == ctx.registry().function(name).unwrap())
}
