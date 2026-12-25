//! Row-pivoted LU. Store multipliers below each pivot in its column;
//! swapping a row moves its already-recorded L entries with it. Skipped
//! columns are free variables. Never divide by a speculative pivot.
use super::{Reduced, Row};
use crate::build;
use verin_algebra::zero::{Zero, classify, normalize};
use verin_kernel::{Ctx, Error, NodeView, Truth};

pub(super) fn reduce(ctx: &Ctx<'_>, rows: &[Row], n: usize) -> Result<Option<Reduced>, Error> {
    let zero = build::integer(ctx, 0)?;
    let one = build::integer(ctx, 1)?;
    let mut a = Vec::with_capacity(rows.len());
    let mut rhs = Vec::with_capacity(rows.len());
    for row in rows {
        ctx.check()?;
        let mut entries = vec![zero; n + 1];
        for &(j, x) in row {
            entries[j] = x;
        }
        rhs.push(entries[n]);
        entries.pop();
        a.push(entries);
    }
    let mut pivots = Vec::new();
    for col in 0..n {
        ctx.check()?;
        let k = pivots.len();
        if k == a.len() {
            break;
        }
        let mut found = None;
        let mut undecided = false;
        for (i, row) in a.iter_mut().enumerate().skip(k) {
            row[col] = normalize(ctx, row[col])?;
            let decided = match classify(ctx, row[col])? {
                Zero::No => Truth::True,
                Zero::Yes => Truth::False,
                Zero::Symbolic => build::decide(ctx, build::not_equal(ctx, row[col], zero)?)?,
            };
            match decided {
                Truth::True => {
                    found = Some(i);
                    break;
                }
                Truth::False => row[col] = zero,
                _ => undecided = true,
            }
        }
        let Some(pivot) = found else {
            if undecided {
                return Ok(None);
            }
            continue;
        };
        a.swap(k, pivot);
        rhs.swap(k, pivot);
        let (top, below) = a.split_at_mut(k + 1);
        let u = &top[k];
        for row in below {
            if row[col] == zero {
                continue;
            }
            let factor = build::divide(ctx, row[col], u[col])?;
            if matches!(ctx.view(factor)?, NodeView::Guarded { .. }) {
                return Ok(None);
            }
            row[col] = factor;
            for j in col + 1..n {
                row[j] = build::subtract(ctx, row[j], ctx.multiply(factor, u[j])?)?;
            }
        }
        pivots.push(col);
    }
    // L z = P b, including the consistency rows of a tall system.
    for i in 0..a.len() {
        ctx.check()?;
        for (k, &col) in pivots.iter().take(i).enumerate() {
            rhs[i] = build::subtract(ctx, rhs[i], ctx.multiply(a[i][col], rhs[k])?)?;
        }
    }
    for &r in &rhs[pivots.len()..] {
        let r = normalize(ctx, r)?;
        let decided = match classify(ctx, r)? {
            Zero::Yes => Truth::True,
            Zero::No => Truth::False,
            Zero::Symbolic => build::decide(ctx, build::equal(ctx, r, zero)?)?,
        };
        match decided {
            Truth::False => return Ok(Some((vec![vec![(n, one)]], vec![]))),
            Truth::True => {}
            _ => return Ok(None),
        }
    }
    // Back-substitute U against z and each free column, returning the
    // normalized rows expected by the common family builder.
    let mut result: Vec<Row> = vec![];
    for (k, &col) in pivots.iter().enumerate().rev() {
        ctx.check()?;
        let mut row = a[k].clone();
        row.push(rhs[k]);
        for solved in &result {
            let j = solved[0].0;
            let factor = row[j];
            row[j] = zero;
            for &(index, v) in &solved[1..] {
                row[index] = build::subtract(ctx, row[index], ctx.multiply(factor, v)?)?;
            }
        }
        let mut normalized = vec![(col, one)];
        for (index, &entry) in row.iter().enumerate().skip(col + 1) {
            if entry != zero {
                let v = build::divide(ctx, entry, row[col])?;
                if matches!(ctx.view(v)?, NodeView::Guarded { .. }) {
                    return Ok(None);
                }
                normalized.push((index, v));
            }
        }
        result.push(normalized);
    }
    result.reverse();
    Ok(Some((result, vec![])))
}
