//! Gauss–Jordan elimination over the rationals, for systems whose
//! coefficients are all numbers: exact, with no case split, and skipping
//! zero entries (sparse systems stay cheap).

use verin_kernel::{Ctx, Error, Integer, Rational};

/// A row's nonzero entries `(column, value)`, in column order.
pub(super) type Sparse = Vec<(usize, Rational)>;

/// The reduced row echelon form of the augmented rows, each row as its
/// nonzero entries.
pub(super) fn reduce(
    ctx: &Ctx<'_>,
    rows: Vec<Sparse>,
    width: usize,
) -> Result<Vec<super::Row>, Error> {
    // Fraction-free updates touch every entry of every row at each pivot:
    // worth it for dense rows (fewer gcds), not for sparse ones.
    let nonzero: usize = rows.iter().map(Vec::len).sum();
    if 2 * nonzero > rows.len() * width {
        let zero = Rational::from_integer(Integer::from_i64(0));
        let mut dense = Vec::with_capacity(rows.len());
        for row in &rows {
            let mut values = vec![zero.clone(); width];
            for (column, value) in row {
                values[*column] = value.clone();
            }
            dense.push(values);
        }
        if let Some(reduced) = fraction_free(ctx, &dense)? {
            return Ok(reduced);
        }
    }
    over_rationals(ctx, rows, width)
}

/// Fraction-free Gauss–Jordan elimination (Bareiss's update applied to
/// every other row): each row is scaled to integers, every update
/// `(p·aᵢⱼ − aᵢ꜀·aₖⱼ)/p₋₁` divides exactly, and each row is divided by its
/// pivot once at the end. `None` if a division is not exact (then the
/// rational elimination runs instead).
fn fraction_free(ctx: &Ctx<'_>, rows: &[Vec<Rational>]) -> Result<Option<Vec<super::Row>>, Error> {
    let run = ctx.run();
    let mut integers: Vec<Vec<Integer>> = Vec::with_capacity(rows.len());
    for row in rows {
        let mut scale = Integer::from_i64(1);
        for value in row {
            let denominator = value.denominator();
            if denominator.to_i64() != Some(1) {
                let common = scale.gcd(denominator, run)?;
                let (part, _) = denominator
                    .divide_floor(&common, run)
                    .map_err(|_| crate::internal("a gcd divides"))?;
                scale = scale.multiply(&part, run)?;
            }
        }
        let mut scaled = Vec::with_capacity(row.len());
        for value in row {
            let (factor, _) = scale
                .divide_floor(value.denominator(), run)
                .map_err(|_| crate::internal("a denominator divides its multiple"))?;
            scaled.push(value.numerator().multiply(&factor, run)?);
        }
        integers.push(scaled);
    }
    let width = integers.first().map_or(0, Vec::len);
    let mut previous = Integer::from_i64(1);
    let mut next = 0;
    let mut pivot_columns = Vec::new();
    for column in 0..width {
        if next == integers.len() {
            break;
        }
        let Some(found) = (next..integers.len()).find(|&r| !integers[r][column].is_zero()) else {
            continue;
        };
        integers.swap(next, found);
        let pivot_row = std::mem::take(&mut integers[next]);
        let pivot = pivot_row[column].clone();
        let unit = previous.to_i64() == Some(1);
        for (r, row) in integers.iter_mut().enumerate() {
            if r == next {
                continue;
            }
            let factor = row[column].clone();
            for c in 0..width {
                let scaled = if row[c].is_zero() {
                    None
                } else {
                    Some(row[c].multiply(&pivot, run)?)
                };
                let updated = match (scaled, factor.is_zero() || pivot_row[c].is_zero()) {
                    (None, true) => continue,
                    (Some(scaled), true) => scaled,
                    (scaled, false) => {
                        let product = factor.multiply(&pivot_row[c], run)?;
                        match scaled {
                            Some(scaled) => scaled.subtract(&product),
                            None => product.negate(),
                        }
                    }
                };
                row[c] = if unit {
                    updated
                } else {
                    let (quotient, remainder) = updated
                        .divide_floor(&previous, run)
                        .map_err(|_| crate::internal("a pivot is nonzero"))?;
                    if !remainder.is_zero() {
                        return Ok(None);
                    }
                    quotient
                };
            }
        }
        integers[next] = pivot_row;
        pivot_columns.push(column);
        previous = pivot;
        next += 1;
    }
    let mut sparse = Vec::with_capacity(integers.len());
    for (index, row) in integers.into_iter().enumerate() {
        let mut entries = Vec::new();
        if let Some(&column) = pivot_columns.get(index) {
            let pivot = row[column].clone();
            for (c, value) in row.into_iter().enumerate() {
                if !value.is_zero() {
                    let entry = Rational::new(value, pivot.clone(), run)
                        .map_err(|_| crate::internal("a pivot is nonzero"))?;
                    entries.push((c, ctx.rational(entry)?));
                }
            }
        }
        sparse.push(entries);
    }
    Ok(Some(sparse))
}

/// Gauss–Jordan elimination over the rationals on sparse rows.
fn over_rationals(
    ctx: &Ctx<'_>,
    mut rows: Vec<Sparse>,
    width: usize,
) -> Result<Vec<super::Row>, Error> {
    let run = ctx.run();
    let entry = |row: &Sparse, column: usize| -> Option<usize> {
        row.binary_search_by_key(&column, |&(c, _)| c).ok()
    };
    let mut next = 0;
    for column in 0..width {
        if next == rows.len() {
            break;
        }
        let Some(found) = (next..rows.len()).find(|&r| entry(&rows[r], column).is_some()) else {
            continue;
        };
        rows.swap(next, found);
        let mut pivot_row = std::mem::take(&mut rows[next]);
        let start = entry(&pivot_row, column).unwrap_or(0);
        pivot_row.drain(..start);
        let pivot = pivot_row[0].1.clone();
        if !(pivot.is_integer() && pivot.numerator().to_i64() == Some(1)) {
            for (_, value) in &mut pivot_row {
                *value = value
                    .divide(&pivot, run)
                    .map_err(|_| crate::internal("a nonzero pivot could not divide"))?;
            }
        }
        for (r, row) in rows.iter_mut().enumerate() {
            if r == next {
                continue;
            }
            let Some(at) = entry(row, column) else {
                continue;
            };
            let factor = row[at].1.clone();
            let mut merged = Vec::with_capacity(row.len() + pivot_row.len());
            let mut own = std::mem::take(row).into_iter().peekable();
            for (c, value) in &pivot_row {
                while let Some((d, _)) = own.peek() {
                    if d >= c {
                        break;
                    }
                    merged.extend(own.next());
                }
                let scaled = factor.multiply(value, run)?;
                let updated = match own.peek() {
                    Some((d, _)) if d == c => {
                        let (_, mine) = own.next().unwrap_or((*c, scaled.clone()));
                        mine.subtract(&scaled, run)?
                    }
                    _ => scaled.negate(),
                };
                if !updated.is_zero() {
                    merged.push((*c, updated));
                }
            }
            merged.extend(own);
            *row = merged;
        }
        rows[next] = pivot_row;
        next += 1;
    }
    let mut sparse = Vec::with_capacity(rows.len());
    for row in rows {
        let mut entries = Vec::with_capacity(row.len());
        for (column, value) in row {
            entries.push((column, ctx.rational(value)?));
        }
        sparse.push(entries);
    }
    Ok(sparse)
}
