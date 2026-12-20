//! FGLM's shape-position case. The last variable is a cyclic vector
//! generator when its powers span the quotient. Work with Krylov columns
//! scaled to integer vectors and solve the dependencies together by exact
//! fraction-free elimination. A singular Krylov matrix is not a failure of
//! FGLM: the general change of order can still proceed.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;

use crate::PolynomialError;

use super::convert;
use super::fglm::{Basis, NormalForms, Row};
use super::sparse::Sparse;

struct Column {
    numerators: Vec<Integer>,
    denominator: Integer,
}

impl Column {
    fn from_rationals(row: &Row, run: &Run) -> Result<Self, PolynomialError> {
        let mut denominator = Integer::ONE;
        for x in row {
            let d = x.denominator();
            if d != &Integer::ONE && d != &denominator {
                let gcd = denominator.gcd(d, run)?;
                denominator = quotient(&denominator, &gcd, run)?.multiply(d, run)?;
            }
        }
        let mut numerators = Vec::with_capacity(row.len());
        for x in row {
            numerators.push(if x.is_zero() {
                Integer::ZERO
            } else {
                x.numerator()
                    .multiply(&quotient(&denominator, x.denominator(), run)?, run)?
            });
        }
        Ok(Self {
            numerators,
            denominator,
        })
    }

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
            for x in &mut self.numerators {
                *x = quotient(x, &common, run)?;
            }
        }
        Ok(self)
    }
}

pub(super) fn basis(
    forms: &mut NormalForms<'_>,
    staircase: &[Vec<u32>],
    width: usize,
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
        let Some(image) = forms.of(&next, 0)? else {
            return Ok(None);
        };
        let col = Column::from_rationals(&image, run)?;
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
                        *out = out.add(&c.multiply(x, run)?);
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
        let Some(image) = forms.of(&variable, 0)? else {
            return Ok(None);
        };
        powers.push(Column::from_rationals(&image, run)?);
    }
    let Some((determinant, solutions)) = solve(&powers, n, run)? else {
        return Ok(None);
    };
    let mut result = Vec::with_capacity(width - 1);
    for (j, coefficients) in solutions
        .iter()
        .enumerate()
        .skip(1)
        .chain(solutions.iter().enumerate().take(1))
    {
        let divisor = determinant.multiply(&powers[n + j].denominator, run)?;
        let mut row = vec![0; width];
        let mut poly = Sparse::with_capacity(width, n + 1);
        let (variable, degree) = if j == 0 {
            (width - 1, n as u32)
        } else {
            (j, 1)
        };
        row[0] = degree;
        row[variable] = degree;
        poly.push(&row, Rational::ONE);
        row[variable] = 0;
        for (i, c) in coefficients.iter().enumerate().rev() {
            if c.is_zero() {
                continue;
            }
            row[0] = i as u32;
            row[width - 1] = i as u32;
            let numerator = c.multiply(&powers[i].denominator, run)?.negate();
            poly.push(&row, Rational::new(numerator, divisor.clone(), run)?);
        }
        result.push(convert::cleared(&poly, run)?);
    }
    Ok(Some(result))
}

/// Solve the first n columns against every remaining column. The solution
/// numerators have common denominator equal to the (signed) last pivot.
fn solve(
    columns: &[Column],
    n: usize,
    run: &Run,
) -> Result<Option<(Integer, Vec<Vec<Integer>>)>, PolynomialError> {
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
    Ok(Some((last, solutions)))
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
