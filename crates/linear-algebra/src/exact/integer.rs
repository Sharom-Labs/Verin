//! Fraction-free (Bareiss) elimination over the integers.
//!
//! After step `k`, entry `(i, j)` below and right of the pivot is the
//! `(k + 2)`-minor of the leading rows `0..=k, i` and columns `0..=k, j`
//! (Sylvester's identity), so every division is exact and entries never
//! grow beyond the size of a minor. The last pivot is the determinant, up
//! to the sign of the row swaps.
//!
//! Verification candidate, written in the Aeneas style.

use verin_execution::Run;
use verin_kernel::{Error, ErrorKind, Integer};

/// The first row at or below `start` with a nonzero entry in `column`.
fn find_pivot(size: usize, entries: &[Integer], start: usize, column: usize) -> Option<usize> {
    let mut found = None;
    for row in start..size {
        if found.is_none() && !entries[row * size + column].is_zero() {
            found = Some(row);
        }
    }
    found
}

fn swap_rows(size: usize, entries: &mut [Integer], first: usize, second: usize) {
    for column in 0..size {
        entries.swap(first * size + column, second * size + column);
    }
}

/// `(a·d − b·c) / previous`, which divides exactly.
fn exact_update(
    pivot: &Integer,
    entry: &Integer,
    left: &Integer,
    above: &Integer,
    previous: &Integer,
    run: &Run,
) -> Result<Integer, Error> {
    let numerator = pivot
        .multiply(entry, run)?
        .subtract(&left.multiply(above, run)?);
    // The first step's divisor is one.
    if *previous == Integer::ONE {
        return Ok(numerator);
    }
    let (quotient, remainder) = numerator.divide_floor(previous, run)?;
    if !remainder.is_zero() {
        return Err(Error::new(
            ErrorKind::Internal,
            "a Bareiss division was not exact; please report this bug",
        ));
    }
    Ok(quotient)
}

fn update_row(
    size: usize,
    entries: &mut [Integer],
    step: usize,
    row: usize,
    previous: &Integer,
    run: &Run,
) -> Result<(), Error> {
    for column in step + 1..size {
        let value = exact_update(
            &entries[step * size + step],
            &entries[row * size + column],
            &entries[row * size + step],
            &entries[step * size + column],
            previous,
            run,
        )?;
        entries[row * size + column] = value;
    }
    Ok(())
}

fn update_block(
    size: usize,
    entries: &mut [Integer],
    step: usize,
    previous: &Integer,
    run: &Run,
) -> Result<(), Error> {
    for row in step + 1..size {
        run.check()?;
        update_row(size, entries, step, row, previous, run)?;
    }
    Ok(())
}

/// The determinant of the `size × size` integer matrix `entries`
/// (row-major).
pub fn determinant(size: usize, entries: Vec<Integer>, run: &Run) -> Result<Integer, Error> {
    let mut entries = entries;
    let mut negative = false;
    let mut previous = Integer::ONE;
    let mut singular = false;
    for step in 0..size {
        if !singular {
            match find_pivot(size, &entries, step, step) {
                None => singular = true,
                Some(found) => {
                    if found != step {
                        swap_rows(size, &mut entries, step, found);
                        negative = !negative;
                    }
                    update_block(size, &mut entries, step, &previous, run)?;
                    previous = entries[step * size + step].clone();
                }
            }
        }
    }
    if singular {
        return Ok(Integer::ZERO);
    }
    Ok(if negative {
        previous.negate()
    } else {
        previous
    })
}
