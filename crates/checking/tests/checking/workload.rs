//! A construction-heavy workload for measuring what recording costs.

use verin_kernel::*;

use crate::support::*;

/// Sums with like terms to collect, products of powers to merge, powers of
/// products to distribute, and inverses to cancel, over `rounds` rounds.
pub fn construction_workload(ctx: &Ctx<'_>, rounds: i64) -> Result<Expr, Error> {
    let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
    let mut total = int(ctx, 0);
    for round in 0..rounds {
        let mut sum = int(ctx, 0);
        for k in 0..12 {
            let coefficient = int(ctx, (round + k) % 7 + 1);
            let term = ctx.multiply(coefficient, ctx.power(x, int(ctx, k % 4))?)?;
            sum = ctx.add(sum, term)?;
        }
        let merged = ctx.multiply(
            ctx.power(x, int(ctx, round % 5 + 1))?,
            ctx.power(x, int(ctx, 2))?,
        )?;
        let distributed = ctx.power(ctx.multiply(x, y)?, int(ctx, 3))?;
        let cancelled = ctx.multiply(y, ctx.power(y, int(ctx, -1))?)?;
        let root = ctx.power(
            int(ctx, 4 * (round % 3 + 1) * (round % 3 + 1)),
            fraction(ctx, 1, 2),
        )?;
        let pieces = [sum, merged, distributed, cancelled, root];
        for piece in pieces {
            total = ctx.add(total, piece)?;
        }
    }
    Ok(total)
}
