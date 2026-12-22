//! Lift a wide Krylov solve from nonsingular prime images. A prime image
//! proves the Krylov columns independent; only exact substitution of all
//! lifted right-hand sides proves the relations over Q.

use verin_arithmetic::Integer;
use verin_execution::Run;
use verin_number_theory::{Modulus, is_prime_u64};

use super::{Column, quotient};

mod certify;
mod crt;
mod derivative;
pub(super) mod wide;
use crate::PolynomialError;
use crate::groebner::lifting::{accumulate, reconstruct, word};

pub(super) fn solve(
    columns: &[Column],
    operator_denominator: &Integer,
    staircase: &[Vec<u32>],
    source: &[crate::groebner::reduction::Element<Integer>],
    run: &Run,
) -> Result<Option<Vec<Column>>, PolynomialError> {
    let n = staircase.len();
    let mut p = (1 << 31) - 1;
    let mut lifted = vec![Integer::ZERO; n * (columns.len() - n)];
    let mut combined = Integer::ONE;
    let mut images = 0usize;
    let mut certificate: Option<Vec<Vec<Integer>>> = None;
    let mut candidate: Option<Vec<Column>> = None;
    for trial in 1..=48 {
        run.check()?;
        while !is_prime_u64(p) {
            p -= 2;
        }
        let field = Modulus::new(p).expect("prime");
        p -= 2;
        let reduced = word::Field::from_modulus(field);
        let Some(image) = image(columns, n, &reduced, run)? else {
            if images == 0 && trial >= 8 {
                break;
            }
            continue;
        };
        if let Some(rows) = candidate.take()
            && matches_image(&rows, &image, &reduced)
        {
            if rows.len() == 1 {
                return Ok(Some(rows));
            }
            if certify::weighted(&rows, columns, staircase, source, run)? {
                let certificate = certificate.as_ref().expect("initialized");
                let bound = certificate
                    .iter()
                    .flatten()
                    .map(Integer::bit_length)
                    .max()
                    .unwrap_or(0);
                // Clear denominators in the last-variable multiplication
                // matrix and the other variables' normal forms. Only primes
                // where these rational maps specialize can certify lifts.
                let denominators = columns[n + 1..]
                    .iter()
                    .try_fold(operator_denominator.clone(), |d, col| {
                        lcm(&d, &col.denominator, run)
                    })?;
                return derivative::undo_weighting(&rows, &denominators, bound, n, run);
            }
        }
        accumulate(lifted.iter_mut().zip(image), &mut combined, field, run)?;
        images += 1;
        if !images.is_multiple_of(4) {
            continue;
        }
        let mut rows = Vec::with_capacity(columns.len() - n);
        for rhs in lifted.chunks_exact(n) {
            let Some(row) = reconstruct(rhs, &combined, run)? else {
                break;
            };
            rows.push(row);
        }
        if rows.len() != columns.len() - n {
            continue;
        }
        if certificate.is_none() {
            certificate = Some(cleared(columns, run)?);
        }
        let certificate = certificate.as_ref().expect("initialized");
        if !verifies(&rows[..1], certificate, n, run)? {
            continue;
        }
        candidate = Some(rows);
    }
    Ok(None)
}

trait ImageField {
    fn modulus(&self) -> Modulus;
    fn residue(&self, value: &Integer) -> u64;
    fn inverse(&self, value: u64) -> Option<u64>;
    fn multiply_add(&self, a: u64, b: u64, c: u64) -> u64;
}

impl ImageField for word::Field {
    fn modulus(&self) -> Modulus {
        self.modulus
    }
    fn residue(&self, value: &Integer) -> u64 {
        self.residue(value)
    }
    fn inverse(&self, value: u64) -> Option<u64> {
        self.modulus.inverse(value)
    }
    fn multiply_add(&self, a: u64, b: u64, c: u64) -> u64 {
        self.reduce(a * b + c)
    }
}

impl ImageField for word::WideField {
    fn modulus(&self) -> Modulus {
        self.modulus
    }
    fn residue(&self, value: &Integer) -> u64 {
        self.residue(value)
    }
    fn inverse(&self, value: u64) -> Option<u64> {
        self.inverse(value)
    }
    fn multiply_add(&self, a: u64, b: u64, c: u64) -> u64 {
        self.multiply_add(a, b, c)
    }
}

fn matches_image(rows: &[Column], image: &[u64], field: &impl ImageField) -> bool {
    let mut image = image.iter().copied();
    rows.iter().all(|row| {
        let Some(inverse) = field.inverse(field.residue(&row.denominator)) else {
            return false;
        };
        row.numerators
            .iter()
            .all(|x| image.next() == Some(field.multiply_add(field.residue(x), inverse, 0)))
    })
}

/// Solve `[A | B]` over one prime field, returning RHS-major coordinates.
/// A denominator divisible by this prime or a singular image is skipped.
fn image(
    columns: &[Column],
    n: usize,
    reduced: &impl ImageField,
    run: &Run,
) -> Result<Option<Vec<u64>>, PolynomialError> {
    let width = columns.len();
    let mut rows = vec![vec![0; width]; n];
    for (j, column) in columns.iter().enumerate() {
        let Some(scale) = reduced.inverse(reduced.residue(&column.denominator)) else {
            return Ok(None);
        };
        for (row, value) in rows.iter_mut().zip(&column.numerators) {
            row[j] = reduced.multiply_add(reduced.residue(value), scale, 0);
        }
    }
    solve_image(rows, n, reduced, run)
}

fn solve_image(
    mut rows: Vec<Vec<u64>>,
    n: usize,
    reduced: &impl ImageField,
    run: &Run,
) -> Result<Option<Vec<u64>>, PolynomialError> {
    let field = reduced.modulus();
    let width = rows[0].len();
    for k in 0..n {
        run.check()?;
        let Some(i) = (k..n).find(|&i| rows[i][k] != 0) else {
            return Ok(None);
        };
        rows.swap(k, i);
        let (above, below) = rows.split_at_mut(k + 1);
        let pivot = &mut above[k];
        let inverse = reduced.inverse(pivot[k]).expect("nonzero field element");
        for x in &mut pivot[k + 1..] {
            *x = reduced.multiply_add(*x, inverse, 0);
        }
        for row in below {
            let coefficient = row[k];
            if coefficient != 0 {
                for (left, &right) in row[k + 1..].iter_mut().zip(&pivot[k + 1..]) {
                    *left = field.subtract(*left, reduced.multiply_add(coefficient, right, 0));
                }
            }
        }
    }
    let mut result = vec![0; n * (width - n)];
    for (j, rhs) in result.chunks_exact_mut(n).enumerate() {
        for i in (0..n).rev() {
            let row = &rows[i];
            rhs[i] = row[n + j];
            for k in i + 1..n {
                rhs[i] = field.subtract(rhs[i], reduced.multiply_add(row[k], rhs[k], 0));
            }
        }
    }
    let (power, rest) = result.split_at_mut(n);
    let mut derivative = vec![0; n];
    derivative[n - 1] = n as u64;
    for i in 1..n {
        derivative[i - 1] = field.negate(reduced.multiply_add(power[i], i as u64, 0));
    }
    for row in rest.chunks_exact_mut(n) {
        let mut product = vec![0; 2 * n - 1];
        for (i, &c) in row.iter().enumerate().filter(|(_, c)| **c != 0) {
            for (entry, &d) in product[i..].iter_mut().zip(&derivative) {
                *entry = reduced.multiply_add(c, d, *entry);
            }
        }
        for i in (n..product.len()).rev() {
            let c = product[i];
            for (entry, &d) in product[i - n..].iter_mut().zip(power.iter()) {
                *entry = reduced.multiply_add(c, d, *entry);
            }
        }
        row.copy_from_slice(&product[..n]);
    }
    Ok(Some(result))
}

fn reconstruct(
    residues: &[Integer],
    modulus: &Integer,
    run: &Run,
) -> Result<Option<Column>, PolynomialError> {
    let bound = Integer::ONE.shift_left((modulus.bit_length() - 1) / 2);
    let mut denominator = Integer::ONE;
    let mut values = Vec::with_capacity(residues.len());
    for residue in residues {
        let value = if residue.is_zero() {
            verin_arithmetic::Rational::ZERO
        } else {
            let Some(value) = reconstruct::fraction(residue, modulus, &bound, run)? else {
                return Ok(None);
            };
            value
        };
        denominator = lcm(&denominator, value.denominator(), run)?;
        values.push(value);
    }
    let numerators = values
        .iter()
        .map(|value| {
            Ok(value
                .numerator()
                .multiply(&quotient(&denominator, value.denominator(), run)?, run)?)
        })
        .collect::<Result<_, PolynomialError>>()?;
    Ok(Some(Column {
        numerators,
        denominator,
    }))
}

fn lcm(a: &Integer, b: &Integer, run: &Run) -> Result<Integer, PolynomialError> {
    Ok(quotient(a, &a.gcd(b, run)?, run)?.multiply(b, run)?)
}

/// Clear one common denominator for the entire augmented matrix.
fn cleared(columns: &[Column], run: &Run) -> Result<Vec<Vec<Integer>>, PolynomialError> {
    let denominator = columns
        .iter()
        .try_fold(Integer::ONE, |d, column| lcm(&d, &column.denominator, run))?;
    columns
        .iter()
        .map(|column| {
            let scale = quotient(&denominator, &column.denominator, run)?;
            column
                .numerators
                .iter()
                .map(|x| Ok(x.multiply(&scale, run)?))
                .collect()
        })
        .collect()
}

fn verifies(
    rows: &[Column],
    columns: &[Vec<Integer>],
    n: usize,
    run: &Run,
) -> Result<bool, PolynomialError> {
    for (row, rhs) in rows.iter().zip(&columns[n..]) {
        for (i, entry) in rhs.iter().enumerate().rev() {
            run.check()?;
            let mut sum = Integer::ZERO;
            for (number, column) in row.numerators.iter().zip(columns) {
                if !number.is_zero() && !column[i].is_zero() {
                    sum = sum.add_owned(number.multiply(&column[i], run)?);
                }
            }
            if sum != row.denominator.multiply(entry, run)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}
