//! FGLM's shape-position case. The last variable is a cyclic vector
//! generator when its powers span the quotient. Work with Krylov columns
//! scaled to integer vectors and solve the dependencies together over
//! the integers, normalizing augmented rows on wider systems. A singular Krylov matrix is not a failure of
//! FGLM: the general change of order can still proceed.

mod modular;

use verin_arithmetic::{ExactDivisor, Integer};
use verin_execution::Run;

use crate::PolynomialError;

use super::coefficients::{Coefficients, Integers};
use super::fglm::{Basis, NormalForms};
use super::sparse::Sparse;

// Cap the size of the exact Krylov certificate used by the weighted lift.
pub(super) const WIDE_LIMIT: usize = 128;

struct Column {
    numerators: Vec<Integer>,
    denominator: Integer,
}

impl Column {
    fn primitive(mut self, run: &Run) -> Result<Self, PolynomialError> {
        let mut common = self.denominator.clone();
        for x in &self.numerators {
            if common == Integer::ONE {
                return Ok(self);
            }
            if !x.is_zero() {
                common = common.gcd(x, run)?;
            }
        }
        if common != Integer::ONE {
            self.denominator = quotient(&self.denominator, &common, run)?;
            Integers { run }.divide_contents(&mut self.numerators, &common)?
        }
        Ok(self)
    }
}

pub(super) fn basis(
    forms: &mut NormalForms<'_>,
    staircase: &[Vec<u32>],
    source: &[super::reduction::Element<Integer>],
    width: usize,
    allow_exact: bool,
    run: &Run,
) -> Result<Option<Basis>, PolynomialError> {
    let n = staircase.len();
    let mut columns = Vec::with_capacity(n);
    let mut denominator = Integer::ONE;
    for row in staircase {
        let mut next = row.clone();
        next[0] = next[0]
            .checked_add(1)
            .ok_or(PolynomialError::ExponentOverflow)?;
        next[width - 1] += 1;
        let Some((numerators, column_denominator)) = forms.integral(&next)? else {
            return Ok(None);
        };
        let col = Column {
            numerators,
            denominator: column_denominator,
        };
        let gcd = denominator.gcd(&col.denominator, run)?;
        denominator = quotient(&denominator, &gcd, run)?.multiply(&col.denominator, run)?;
        columns.push(col);
    }
    for col in &mut columns {
        let factor = quotient(&denominator, &col.denominator, run)?;
        for x in &mut col.numerators {
            *x = x.multiply(&factor, run)?;
        }
    }
    // A large quotient with a singular Krylov image may still have a
    // small exact change of order. Keep the quotient action but leave the
    // monomial traversal to decide its own pivots over the rationals.
    if allow_exact && n >= 96 && modular::wide::likely_singular(&columns, &denominator, run)? {
        forms.remember_last_axis(
            std::iter::empty(),
            columns.into_iter().map(|column| column.numerators),
            denominator,
        );
        return Ok(None);
    }
    let mut powers = Vec::with_capacity(n + 1);
    let mut one = vec![Integer::ZERO; n];
    one[0] = Integer::ONE;
    powers.push(Column {
        numerators: one,
        denominator: Integer::ONE,
    });
    for i in 0..n {
        run.check()?;
        let before = &powers[i];
        let mut numerators = vec![Integer::ZERO; n];
        for (x, col) in before.numerators.iter().zip(&columns) {
            if !x.is_zero() {
                for (out, c) in numerators.iter_mut().zip(&col.numerators) {
                    if !c.is_zero() {
                        let product = c.multiply(x, run)?;
                        *out = std::mem::replace(out, Integer::ZERO).add_owned(product);
                    }
                }
            }
        }
        let denominator = before.denominator.multiply(&denominator, run)?;
        powers.push(
            Column {
                numerators,
                denominator,
            }
            .primitive(run)?,
        );
    }
    for i in 1..width - 1 {
        let mut variable = vec![0; width];
        variable[0] = 1;
        variable[i] = 1;
        let Some((numerators, denominator)) = forms.integral(&variable)? else {
            return Ok(None);
        };
        powers.push(Column {
            numerators,
            denominator,
        });
    }
    // The wide modular route uses the graded basis to certify the
    // derivative-weighted coordinates. The bivariate order conversion
    // supplies a swapped lexicographic basis instead.
    // Dimension alone overestimates the elimination work for sparse
    // Krylov matrices: the exact solver skips zero elimination entries.
    // Leave matrices averaging at most two entries per column on that
    // path rather than paying for modular images and certification.
    let solutions = if width >= 5 && (65..=WIDE_LIMIT).contains(&n) && !allow_exact {
        modular::wide::solve(&powers, &columns, &denominator, staircase, source, run)?
    } else if width >= 5
        && (32..=64).contains(&n)
        && powers[..n]
            .iter()
            .flat_map(|col| &col.numerators)
            .filter(|value| !value.is_zero())
            .nth(2 * n)
            .is_some()
    {
        modular::solve(&powers, &denominator, staircase, source, run)?
    } else {
        None
    };
    let solutions = if let Some(rows) = solutions {
        rows
    } else if allow_exact {
        let Some(Solution {
            denominator,
            numerators,
        }) = solve(&powers, n, run)?
        else {
            // Failure to span does not invalidate the exact images of the
            // powers. The general traversal can reuse them when reducing
            // pure powers or mixed monomials with pure powers in their tails.
            forms.remember_last_axis(
                powers
                    .into_iter()
                    .take(n + 1)
                    .map(|column| (column.numerators, column.denominator)),
                columns.into_iter().map(|column| column.numerators),
                denominator,
            );
            return Ok(None);
        };
        numerators
            .into_iter()
            .enumerate()
            .map(|(j, values)| {
                let denominator = denominator.multiply(&powers[n + j].denominator, run)?;
                let numerators = values
                    .into_iter()
                    .zip(&powers)
                    .map(|(value, power)| value.multiply(&power.denominator, run))
                    .collect::<Result<_, _>>()?;
                Ok(Column {
                    numerators,
                    denominator,
                })
            })
            .collect::<Result<Vec<_>, PolynomialError>>()?
    } else {
        return Ok(None);
    };
    let ring = Integers { run };
    let mut result = Vec::with_capacity(width - 1);
    for (j, solution) in solutions
        .iter()
        .enumerate()
        .skip(1)
        .chain(solutions.iter().enumerate().take(1))
    {
        let mut row = vec![0; width];
        let mut poly = Sparse::with_capacity(width, n + 1);
        let (variable, degree) = if j == 0 {
            (width - 1, n as u32)
        } else {
            (j, 1)
        };
        row[0] = degree;
        row[variable] = degree;
        // All coefficients already have the same denominator. Build the
        // scaled integer row directly: removing its signed content gives
        // exactly the row obtained by clearing the monic rational row.
        poly.push(&row, solution.denominator.clone());
        row[variable] = 0;
        for (i, c) in solution.numerators.iter().enumerate().rev() {
            if c.is_zero() {
                continue;
            }
            row[0] = i as u32;
            row[width - 1] = i as u32;
            poly.push(&row, c.clone().negate());
        }
        super::reduction::remove_content(&ring, &mut poly)?;
        result.push(poly);
    }
    Ok(Some(result))
}

struct Solution {
    /// A nonzero common denominator for all solution columns.
    denominator: Integer,
    numerators: Vec<Vec<Integer>>,
}

/// Solve the first n columns against every remaining column.
fn solve(columns: &[Column], n: usize, run: &Run) -> Result<Option<Solution>, PolynomialError> {
    // On wider Krylov systems, removing row content costs less than
    // multiplying and dividing the much larger unnormalized minors.
    if n >= 32 {
        return primitive_solve(columns, n, run);
    }
    let mut rows: Vec<Vec<_>> = (0..n)
        .map(|i| columns.iter().map(|c| c.numerators[i].clone()).collect())
        .collect();
    let mut last = Integer::ONE;
    for k in 0..n {
        run.check()?;
        let Some(pivot) = (k..n)
            .filter(|&i| !rows[i][k].is_zero())
            .min_by_key(|&i| rows[i][k].bit_length())
        else {
            return Ok(None);
        };
        rows.swap(k, pivot);
        let (above, below) = rows.split_at_mut(k + 1);
        let pivot = &above[k];
        if pivot[k] != last || below.iter().any(|r| !r[k].is_zero()) {
            for row in below {
                let coefficient = std::mem::replace(&mut row[k], Integer::ZERO);
                for j in k + 1..columns.len() {
                    let value = row[j]
                        .multiply(&pivot[k], run)?
                        .subtract(&pivot[j].multiply(&coefficient, run)?);
                    row[j] = quotient(&value, &last, run)?;
                }
            }
        }
        last = pivot[k].clone();
    }
    let mut solutions = Vec::with_capacity(columns.len() - n);
    for rhs in n..columns.len() {
        let mut solution = vec![Integer::ZERO; n];
        for i in (0..n).rev() {
            let mut value = rows[i][rhs].multiply(&last, run)?;
            for (a, x) in rows[i][i + 1..n].iter().zip(&solution[i + 1..]) {
                value = value.subtract(&a.multiply(x, run)?);
            }
            solution[i] = quotient(&value, &rows[i][i], run)?;
        }
        solutions.push(solution);
    }
    Ok(Some(Solution {
        denominator: last,
        numerators: solutions,
    }))
}

/// Fraction-free elimination with the content of each augmented row
/// removed. Scaling an equation by a nonzero rational preserves its
/// solutions and can bound intermediate coefficients independently of
/// the unreduced minors of the Krylov matrix.
fn primitive_solve(
    columns: &[Column],
    n: usize,
    run: &Run,
) -> Result<Option<Solution>, PolynomialError> {
    let ring = Integers { run };
    let mut rows: Vec<Vec<_>> = (0..n)
        .map(|i| columns.iter().map(|c| c.numerators[i].clone()).collect())
        .collect();
    let mut quotients = Vec::with_capacity(columns.len());
    for k in 0..n {
        run.check()?;
        let Some(pivot) = (k..n)
            .filter(|&i| !rows[i][k].is_zero())
            .min_by_key(|&i| rows[i][k].bit_length())
        else {
            return Ok(None);
        };
        rows.swap(k, pivot);
        let (above, below) = rows.split_at_mut(k + 1);
        let pivot = &above[k];
        for row in below {
            let coefficient = std::mem::replace(&mut row[k], Integer::ZERO);
            if coefficient.is_zero() {
                continue;
            }
            let (scale, multiplier) = ring.elimination(&coefficient, &pivot[k])?;
            let multiplier = multiplier.negate();
            let tail = &mut row[k + 1..];
            for (left, right) in tail.iter_mut().zip(&pivot[k + 1..]) {
                *left = ring.scaled_sum_owned(scale.as_ref(), left, &multiplier, right)?;
            }
            remove_row_content(tail, &mut quotients, &ring)?;
        }
    }
    let width = columns.len() - n;
    let mut solution = vec![Integer::ZERO; n * width];
    let mut denominator = Integer::ONE;
    for i in (0..n).rev() {
        run.check()?;
        let mut current = Vec::with_capacity(width);
        for rhs in 0..width {
            let mut value = rows[i][n + rhs].multiply(&denominator, run)?;
            for j in i + 1..n {
                value = value.subtract(&rows[i][j].multiply(&solution[j * width + rhs], run)?);
            }
            current.push(value);
        }
        // Do not multiply the common denominator by factors of the
        // pivot that already divide every new numerator.
        let mut factor = rows[i][i].abs();
        for value in &current {
            if factor == Integer::ONE {
                break;
            }
            factor = factor.gcd(value, run)?;
        }
        let pivot = quotient(&rows[i][i], &factor, run)?;
        denominator = denominator.multiply(&pivot, run)?;
        for value in &mut solution[(i + 1) * width..] {
            *value = value.multiply(&pivot, run)?;
        }
        for (out, value) in solution[i * width..(i + 1) * width].iter_mut().zip(current) {
            *out = quotient(&value, &factor, run)?;
        }
    }
    Ok(Some(Solution {
        denominator,
        numerators: (0..width)
            .map(|j| (0..n).map(|i| solution[i * width + j].clone()).collect())
            .collect(),
    }))
}

/// A row divisor divides any sums of the row entries. On wide rows, try
/// the gcd of two disjoint sums, checking the quotients themselves rather
/// than running the full Euclidean algorithm once per entry. A sum may
/// acquire accidental factors; a failed check leaves the row untouched.
fn remove_row_content(
    row: &mut [Integer],
    quotients: &mut Vec<Integer>,
    ring: &Integers<'_>,
) -> Result<(), PolynomialError> {
    let run = ring.run();
    let mut content = Integer::ZERO;
    if row.len() >= 12
        && row
            .iter()
            .find(|c| !c.is_zero())
            .is_some_and(|c| c.bit_length() >= 512)
    {
        let mut sums = [Integer::ZERO, Integer::ZERO];
        for (i, value) in row.iter().enumerate() {
            let sum = &mut sums[i % 2];
            *sum = sum.add(value);
        }
        content = sums[0].gcd(&sums[1], run)?;
        for _ in 0..2 {
            if content == Integer::ONE {
                return Ok(());
            }
            if content.bit_length() <= 64 {
                break;
            }
            let mut divisor = ExactDivisor::new(&content).ok_or(PolynomialError::NotDivisible)?;
            quotients.clear();
            for value in row.iter() {
                let Some(quotient) = divisor.quotient(value, run)? else {
                    content = content.gcd(value, run)?;
                    break;
                };
                quotients.push(quotient);
            }
            if quotients.len() == row.len() {
                // Because the divisor is a gcd of row sums (possibly
                // narrowed by entries), exact divisibility proves maximality.
                for (value, quotient) in row.iter_mut().zip(quotients.drain(..)) {
                    *value = quotient;
                }
                return Ok(());
            }
        }
        quotients.clear();
    }
    for value in row.iter() {
        if content == Integer::ONE {
            return Ok(());
        }
        if !value.is_zero() {
            content = content.gcd(value, run)?;
        }
    }
    if content > Integer::ONE {
        ring.divide_contents(row, &content)?;
    }
    Ok(())
}

fn quotient(a: &Integer, b: &Integer, run: &Run) -> Result<Integer, PolynomialError> {
    if b == &Integer::ONE {
        return Ok(a.clone());
    }
    let (q, r) = a.divide_floor(b, run)?;
    if !r.is_zero() {
        return Err(PolynomialError::NotDivisible);
    }
    Ok(q)
}
