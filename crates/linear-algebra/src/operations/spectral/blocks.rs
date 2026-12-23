//! Structural diagonalizability proofs across independent coordinate blocks.

use verin_kernel::{Ctx, Error, FactBits, Truth};

use super::parameters;
use crate::matrix::Dense;

pub(super) fn diagonalizable(ctx: &Ctx<'_>, a: &Dense) -> Result<Truth, Error> {
    if a.rows < 3 {
        // The structural tests already decide all decomposable 2×2 cases.
        return Ok(Truth::Unknown);
    }
    for &entry in &a.entries {
        ctx.check()?;
        if !ctx.facts(entry)?.is_finite_scalar() {
            return Ok(Truth::Unknown);
        }
    }
    let mut unresolved = (0..a.rows).collect::<Vec<_>>();
    let mut answer = Truth::True;
    let zero =
        |entry| -> Result<bool, Error> { Ok(ctx.facts(entry)?.bits.contains(FactBits::ZERO)) };
    while let Some(seed) = unresolved.pop() {
        // Coordinates are independent only when both directions across a
        // proposed separation are proved zero. A possible coupling suffices
        // to keep two coordinates in the same block.
        let mut indices = vec![seed];
        let mut at = 0;
        while at < indices.len() && !unresolved.is_empty() {
            ctx.check()?;
            let i = indices[at];
            let mut candidate = 0;
            while candidate < unresolved.len() {
                let j = unresolved[candidate];
                if zero(a.entry(i, j))? && zero(a.entry(j, i))? {
                    candidate += 1;
                } else {
                    indices.push(unresolved.swap_remove(candidate));
                }
            }
            at += 1;
        }
        let n = indices.len();
        if n == a.rows {
            return Ok(Truth::Unknown);
        }
        if n == 1 {
            continue;
        }
        // Preserve triangular structure when extracting the principal block.
        indices.sort_unstable();
        let mut entries = Vec::with_capacity(n * n);
        for &i in &indices {
            for &j in &indices {
                entries.push(a.entry(i, j));
            }
        }
        let block = Dense {
            rows: n,
            columns: n,
            entries,
        };
        // A direct sum is diagonalizable iff each block is. Coinciding
        // eigenvalues in different blocks do not require an extra proof.
        match parameters::diagonalizable(ctx, &block)? {
            Truth::False => return Ok(Truth::False),
            Truth::True => (),
            _ => answer = Truth::Unknown,
        }
    }
    Ok(answer)
}
