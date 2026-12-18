//! The structural operations: free symbols, operation counts,
//! substitution, and lifting repeated parts.

mod free_symbols;
mod operation_count;
mod piecewise;
mod properties;
mod repeated;
mod substitution;

use verin_kernel::*;

use crate::support::*;

/// `x - y` as Verin builds it: `x + (-1)·y`.
pub fn subtract(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Expr {
    add(ctx, &[a, multiply(ctx, &[int(ctx, -1), b])])
}

pub fn divide(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Expr {
    multiply(ctx, &[a, power(ctx, b, int(ctx, -1))])
}

pub fn tuple(ctx: &Ctx<'_>, items: &[Expr]) -> Expr {
    ctx.construct_builtin(BuiltinFunction::Tuple, items)
        .unwrap()
}

/// `name(t)` for an undefined function `name` (a symbol applied as a head).
pub fn applied(ctx: &Ctx<'_>, name: &str, argument: Expr) -> Expr {
    ctx.apply(symbol(ctx, name), &[argument]).unwrap()
}
