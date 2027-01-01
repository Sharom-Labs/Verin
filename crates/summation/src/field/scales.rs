//! Multiplicative relations between rational numbers.

use verin_kernel::{Ctx, Error, Integer, Rational};

/// The exponents of positive rational numbers over a basis of coprime
/// integers, one row for each of these; `None` when a number is not
/// positive.
pub(super) fn rational_exponents(
    ctx: &Ctx<'_>,
    values: &[Rational],
) -> Result<Option<Vec<Vec<i64>>>, Error> {
    if values.iter().any(|value| value.signum() <= 0) {
        return Ok(None);
    }
    let run = ctx.run();
    let mut basis: Vec<Integer> = Vec::new();
    let mut waiting: Vec<Integer> = Vec::new();
    for value in values {
        waiting.push(value.numerator().clone());
        waiting.push(value.denominator().clone());
    }
    // Each step keeps the products of powers that can be written, and
    // makes the product of all entries smaller or their number larger.
    'next: while let Some(value) = waiting.pop() {
        ctx.check()?;
        if value == Integer::ONE {
            continue;
        }
        for index in 0..basis.len() {
            let common = basis[index].gcd(&value, run)?;
            if common == Integer::ONE {
                continue;
            }
            if basis[index] == value {
                continue 'next;
            }
            let old = basis.swap_remove(index);
            waiting.push(old.divide_floor(&common, run)?.0);
            waiting.push(value.divide_floor(&common, run)?.0);
            waiting.push(common);
            continue 'next;
        }
        basis.push(value);
    }
    let mut rows = Vec::with_capacity(basis.len());
    for base in &basis {
        let mut row = Vec::with_capacity(values.len());
        for value in values {
            let mut exponent = 0;
            for (part, sign) in [(value.numerator(), 1), (value.denominator(), -1)] {
                let mut part = part.clone();
                loop {
                    let (quotient, remainder) = part.divide_floor(base, run)?;
                    if !remainder.is_zero() {
                        break;
                    }
                    part = quotient;
                    exponent += sign;
                }
            }
            row.push(exponent);
        }
        rows.push(row);
    }
    Ok(Some(rows))
}
