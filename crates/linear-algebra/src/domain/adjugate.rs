//! The adjugate over the entry domain, division-free.
//!
//! Small multivariate matrices share the minors of row prefixes directly.
//! The general method instead chooses its result by rank:
//!
//! - **Full rank:** fraction-free Gauss-Jordan on `[M·A | M]` (rows `M`
//!   cleared of denominators) ends at `[D·I | R]` with `R = D·A⁻¹`, and
//!   `det A = s·D / Π m` (`s` the swaps' sign), so `adj A = det A · A⁻¹ =
//!   s·R / Π m`.
//! - **Rank below `n − 1`:** every minor of size `n − 1` vanishes, so the
//!   adjugate is zero.
//! - **Rank `n − 1`:** Cayley-Hamilton on `A = N / d`: with
//!   `det(x·I − N) = x^n + c_1·x^(n−1) + ... + c_n`,
//!   `adj A = (−1)^(n−1)·(N^(n−1) + c_1·N^(n−2) + ... + c_(n−1)·I) / d^(n−1)`,
//!   by Horner's rule on matrices.

use verin_kernel::{Ctx, Error, Expr, Integer};

use super::berkowitz::characteristic_coefficients;
use super::elimination::eliminate;
use super::gaussian::Gaussian;
use super::polynomial::Polynomial;
use super::power::product;
use super::{Domain, Reach, read_matrix};
use crate::matrix::Dense;

/// The adjugate's entries (row-major, expanded), or `None` outside the
/// domain.
pub(crate) fn adjugate(ctx: &Ctx<'_>, dense: &Dense) -> Result<Option<Vec<Expr>>, Error> {
    let n = dense.rows;
    let total = 2 * n;
    let (zero, one) = (ctx.integer(Integer::ZERO)?, ctx.integer(Integer::ONE)?);
    let mut joined = Vec::with_capacity(n * total);
    for row in 0..n {
        joined.extend((0..n).map(|column| dense.entry(row, column)));
        joined.extend((0..n).map(|column| if column == row { one } else { zero }));
    }
    let Some(read) = read_matrix(ctx, n, total, &joined, Reach::Minors)? else {
        return Ok(None);
    };
    let (mut domain, entries, multipliers) = read.by_rows(ctx)?;
    // The subset table grows exponentially with n. For small multivariate
    // matrices it avoids forming and dividing products of expanded minors.
    if (3..=6).contains(&n) && domain.variables.len() >= 2 {
        return shared_minors(ctx, &mut domain, n, &entries, &multipliers).map(Some);
    }
    let elimination = eliminate(&mut domain.arithmetic, n, total, entries, n, true)?;
    let rank = elimination.pivots.len();
    if rank + 1 < n {
        return Ok(Some(vec![zero; n * n]));
    }
    if rank < n {
        return cayley_hamilton(ctx, dense);
    }
    let mut scale = Integer::ONE;
    for multiplier in &multipliers {
        scale = scale.multiply(multiplier, ctx.run())?;
    }
    let mut written = Vec::with_capacity(n * n);
    for row in 0..n {
        for column in 0..n {
            let entry = elimination.at(row, n + column);
            let signed = if elimination.negated {
                entry.negate()
            } else {
                entry.clone()
            };
            written.push(domain.expression(ctx, &signed, &scale)?);
        }
    }
    Ok(Some(written))
}

/// The cofactor with row `r` deleted uses the first `k` rows other than
/// `r` at level `k`. Deletions beyond that prefix all share one row set.
/// Column subsets are indexed by their bit mask; expand on the last row.
fn shared_minors(
    ctx: &Ctx<'_>,
    domain: &mut Domain<'_>,
    n: usize,
    entries: &[Polynomial],
    multipliers: &[Integer],
) -> Result<Vec<Expr>, Error> {
    let (subsets, mut previous) = cofactor_minors(domain, n, entries, 2 * n)?;
    let zero = ctx.integer(Integer::ZERO)?;
    let mut written = vec![zero; n * n];
    let all = subsets - 1;
    for deleted in 0..n {
        let mut scale = Integer::ONE;
        for (row, multiplier) in multipliers.iter().enumerate() {
            if row != deleted {
                scale = scale.multiply(multiplier, ctx.run())?;
            }
        }
        for column in 0..n {
            let mut minor =
                std::mem::take(&mut previous[deleted * subsets + (all ^ (1 << column))]);
            if !(deleted + column).is_multiple_of(2) {
                minor = minor.negate();
            }
            written[column * n + deleted] = domain.expression(ctx, &minor, &scale)?;
        }
    }
    Ok(written)
}

/// The unsigned cofactors as a subset table, shared with small inverses.
pub(crate) fn cofactor_minors(
    domain: &mut Domain<'_>,
    n: usize,
    entries: &[Polynomial],
    stride: usize,
) -> Result<(usize, Vec<Polynomial>), Error> {
    let subsets = 1usize << n;
    let mut previous = vec![Polynomial::zero(); 2 * subsets];
    for column in 0..n {
        previous[1 << column] = entries[stride + column].clone();
        previous[subsets + (1 << column)] = entries[column].clone();
    }
    for count in 2..n {
        domain.arithmetic.run.check()?;
        let mut next = vec![Polynomial::zero(); (count + 1) * subsets];
        for subset in 1..subsets {
            if subset.count_ones() as usize != count {
                continue;
            }
            for deleted in 0..=count {
                let last = if deleted == count { count - 1 } else { count };
                let row = &entries[last * stride..last * stride + n];
                let prefix = deleted.min(count - 1) * subsets;
                let mut remaining = subset;
                let mut subtract = count.is_multiple_of(2);
                let summands = std::iter::from_fn(|| {
                    if remaining == 0 {
                        return None;
                    }
                    let column = remaining.trailing_zeros() as usize;
                    let bit = 1 << column;
                    remaining ^= bit;
                    let negate = subtract;
                    subtract = !subtract;
                    Some((&previous[prefix + (subset ^ bit)], &row[column], negate))
                });
                next[deleted * subsets + subset] = domain.arithmetic.signed_dot(summands)?;
            }
        }
        previous = next;
    }
    Ok((subsets, previous))
}

fn cayley_hamilton(ctx: &Ctx<'_>, dense: &Dense) -> Result<Option<Vec<Expr>>, Error> {
    let n = dense.rows;
    let Some(read) = read_matrix(ctx, n, n, &dense.entries, Reach::Products)? else {
        return Ok(None);
    };
    let (mut domain, entries, denominator) = read.whole(ctx)?;
    let arithmetic = &mut domain.arithmetic;
    let coefficients = characteristic_coefficients(arithmetic, n, &entries)?;
    // B_0 = I; B_k = N·B_(k−1) + c_k·I.
    let mut current = identity(n);
    for coefficient in coefficients.iter().take(n).skip(1) {
        let mut next = product(arithmetic, n, &entries, &current)?;
        let one = Polynomial::one();
        for index in 0..n {
            let at = index * n + index;
            next[at] = arithmetic.dot(&[&next[at], coefficient], &[&one, &one])?;
        }
        current = next;
    }
    let mut scale = Integer::ONE;
    for _ in 1..n {
        scale = scale.multiply(&denominator, ctx.run())?;
    }
    let negate = n.is_multiple_of(2);
    let mut written = Vec::with_capacity(n * n);
    for entry in &current {
        let signed = if negate {
            entry.negate()
        } else {
            entry.clone()
        };
        written.push(domain.expression(ctx, &signed, &scale)?);
    }
    Ok(Some(written))
}

fn identity(n: usize) -> Vec<Polynomial> {
    let mut entries = vec![Polynomial::zero(); n * n];
    for index in 0..n {
        entries[index * n + index] = Polynomial::constant(Gaussian::ONE);
    }
    entries
}
