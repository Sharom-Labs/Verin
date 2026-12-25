//! Zippel's sparse interpolation for one image of Brown's algorithm
//! (Zippel 1979; the normalization by unknown scales of de Kleine,
//! Monagan, and Wittkopf 2005).
//!
//! After one image `g₁` of the gcd at `x_v = α₁` (computed densely), the
//! image at another `α` is assumed to have the same monomials. Its
//! coefficients are then the solution of a linear system: at points `βʲ`
//! for `x_1..x_{v-1}` (powers of one point, so each monomial's next value
//! is one product away), the gcd in `x_0` of the univariate images is the
//! image `g(x_0, β)` up to an unknown scale `m_β` (the univariate gcd is
//! monic, `g` need not be), so each power of `x_0` gives
//! `Σ c_t t(β) = m_β h_β[e]`, with one scale fixed to 1. The unknowns of
//! one power meet only the scales, so each power is eliminated alone;
//! when one term leads in `x_0` the scales are known outright. A small
//! gcd needs a few univariate gcds instead of the dense grid over every
//! variable.
//!
//! An image found this way is only used after it divides both images
//! exactly (which also gives the cofactors); the assumed monomials may be
//! wrong (an unlucky `α₁`), and then the dense image is computed instead.
//! A common divisor with the expected leading monomial is all Brown's
//! interpolation and its final checks need: those prove the result.

use verin_execution::Run;
use verin_number_theory::Modulus;

use super::modular::evaluation_point;
use crate::multivariate::modular::ModularMultivariate;
use crate::{ModularPolynomial, PolynomialError};

type Image = (
    ModularMultivariate,
    ModularMultivariate,
    ModularMultivariate,
);

/// Unknown coefficients beyond which the linear algebra costs more than
/// the dense image.
const MAXIMUM_TERMS: usize = 2048;

/// Points tried beyond the count the unknowns need.
const EXTRA_POINTS: usize = 4;

/// `(g, a / g, b / g)` with `g` the monic gcd image with the monomials of
/// `form`, for `a`, `b` in the first `level` variables; `None` to compute
/// the image densely instead.
pub(super) fn sparse_image(
    a: &ModularMultivariate,
    b: &ModularMultivariate,
    form: &ModularMultivariate,
    level: usize,
    run: &Run,
) -> Result<Option<Image>, PolynomialError> {
    let modulus = a.modulus;
    let unknowns = form.terms.len();
    let main_degree = form.degree_in(0) as usize;
    if level < 3 || main_degree == 0 || unknowns > MAXIMUM_TERMS {
        return Ok(None);
    }
    let left_degree = a.degree_in(0) as usize;
    let right_degree = b.degree_in(0) as usize;
    if main_degree.max(left_degree).max(right_degree) >= super::super::MAX_SLOTS {
        return Err(PolynomialError::Undecided);
    }
    let mut groups = vec![Vec::new(); main_degree + 1];
    for (term, (exponents, _)) in form.terms.iter().enumerate() {
        groups[exponents[0] as usize].push(term);
    }
    let widest = groups.iter().map(Vec::len).max().unwrap_or(0);
    // A single term leading in `x_0` fixes every scale (to its value), so
    // the powers' systems are independent. Otherwise each point adds
    // `main_degree + 1` equations and one scale.
    let single_lead = groups[main_degree].len() == 1;
    let needed = if single_lead {
        widest
    } else {
        widest.max((unknowns - 1).div_ceil(main_degree) + 1)
    };
    let limit = needed + EXTRA_POINTS;
    // Points `β^j` (Zippel): each monomial's value at the next point is
    // its value at the last times its value at `β`, one multiplication.
    let beta: Vec<u64> = (1..level)
        .map(|variable| evaluation_point(modulus, 131 + variable as u64))
        .collect();
    let left_base = term_values(a, &beta, modulus);
    let right_base = term_values(b, &beta, modulus);
    let form_base = term_values(form, &beta, modulus);
    let mut left_values = left_base.clone();
    let mut right_values = right_base.clone();
    let mut values = form_base.clone();
    let mut points: Vec<(Vec<u64>, ModularPolynomial)> = Vec::new();
    let mut tried = 0usize;
    while points.len() < limit {
        run.check()?;
        if tried > 0 {
            advance(&mut left_values, &left_base, modulus);
            advance(&mut right_values, &right_base, modulus);
            advance(&mut values, &form_base, modulus);
        }
        tried += 1;
        let left = univariate(a, &left_values, modulus);
        let right = univariate(b, &right_values, modulus);
        if left.degree() != Some(left_degree) || right.degree() != Some(right_degree) {
            if tried > 4 * limit {
                return Ok(None);
            }
            continue;
        }
        let image = left.gcd_only(&right, run)?;
        if image.degree() != Some(main_degree) {
            return Ok(None);
        }
        points.push((values.clone(), image));
        if points.len() < needed {
            continue;
        }
        let solution = if single_lead {
            solve_scaled(&groups, &points, unknowns, modulus, run)?
        } else {
            solve_blocks(&groups, &points, unknowns, modulus, run)?
        };
        let Some(solution) = solution else {
            continue;
        };
        let terms: Vec<(Vec<u32>, u64)> = form
            .terms
            .iter()
            .zip(&solution)
            .filter(|(_, value)| **value != 0)
            .map(|((exponents, _), value)| (exponents.clone(), *value))
            .collect();
        if terms.first().map(|term| &term.0) != form.terms.first().map(|term| &term.0) {
            return Ok(None);
        }
        let gcd = ModularMultivariate {
            modulus,
            variable_count: a.variable_count,
            terms,
        };
        let Some(inverse) = modulus.inverse(gcd.leading_coefficient()) else {
            return Ok(None);
        };
        let gcd = gcd.scale(inverse);
        let Some(left) = a.divide_exact(&gcd, run)? else {
            return Ok(None);
        };
        let Some(right) = b.divide_exact(&gcd, run)? else {
            return Ok(None);
        };
        return Ok(Some((gcd, left, right)));
    }
    Ok(None)
}

/// The coefficients from the points' images, or `None` when they are not
/// yet determined (or inconsistent). The unknowns of one power of `x_0`
/// meet only the scales, so each power is eliminated on its own: what is
/// left of its equations constrains the scales alone, a small system;
/// then each coefficient follows from its pivot row.
fn solve_blocks(
    groups: &[Vec<usize>],
    points: &[(Vec<u64>, ModularPolynomial)],
    unknowns: usize,
    modulus: Modulus,
    run: &Run,
) -> Result<Option<Vec<u64>>, PolynomialError> {
    let scales = points.len() - 1;
    // Per row: scale coefficients, then the right-hand side.
    let mut scale_rows: Vec<Vec<u64>> = Vec::new();
    let mut pivots: Vec<(usize, Vec<u64>)> = Vec::with_capacity(unknowns);
    for (power, group) in groups.iter().enumerate() {
        run.check()?;
        let width = group.len();
        let mut rows: Vec<Vec<u64>> = points
            .iter()
            .enumerate()
            .map(|(j, (values, image))| {
                let mut row = Vec::with_capacity(width + scales + 1);
                row.extend(group.iter().map(|&term| values[term]));
                row.resize(width + scales + 1, 0);
                let coefficient = image.coefficient(power);
                if j == 0 {
                    row[width + scales] = coefficient;
                } else {
                    row[width + j - 1] = modulus.negate(coefficient);
                }
                row
            })
            .collect();
        let Some(rank) = reduce(&mut rows, width, modulus)? else {
            return Ok(None);
        };
        for (column, row) in rows.iter().take(rank).enumerate() {
            pivots.push((group[column], row[width..].to_vec()));
        }
        scale_rows.extend(rows.into_iter().skip(rank).map(|row| row[width..].to_vec()));
    }
    let values = if scales == 0 {
        if scale_rows.iter().any(|row| row[0] != 0) {
            return Ok(None);
        }
        Vec::new()
    } else {
        if scale_rows.len() < scales {
            return Ok(None);
        }
        let Some(values) = solve(&mut scale_rows, scales, modulus, run)? else {
            return Ok(None);
        };
        values
    };
    let mut solution = vec![0u64; unknowns];
    for (term, row) in pivots {
        let mut value = row[scales];
        for (coefficient, scale) in row.iter().zip(&values) {
            value = modulus.subtract(value, modulus.multiply(*coefficient, *scale));
        }
        solution[term] = value;
    }
    Ok(Some(solution))
}

/// The coefficients when the leading coefficient in `x_0` is one term
/// `t` (taken as 1): the image at a point is then `t(β)` times the monic
/// univariate gcd, and each power's coefficients solve their own system.
fn solve_scaled(
    groups: &[Vec<usize>],
    points: &[(Vec<u64>, ModularPolynomial)],
    unknowns: usize,
    modulus: Modulus,
    run: &Run,
) -> Result<Option<Vec<u64>>, PolynomialError> {
    let lead = groups[groups.len() - 1][0];
    let mut solution = vec![0u64; unknowns];
    for (power, group) in groups.iter().enumerate() {
        run.check()?;
        let width = group.len();
        let mut rows: Vec<Vec<u64>> = points
            .iter()
            .map(|(values, image)| {
                let mut row = Vec::with_capacity(width + 1);
                row.extend(group.iter().map(|&term| values[term]));
                row.push(modulus.multiply(values[lead], image.coefficient(power)));
                row
            })
            .collect();
        let Some(rank) = reduce(&mut rows, width, modulus)? else {
            return Ok(None);
        };
        if rows[rank..].iter().any(|row| row[width] != 0) {
            return Ok(None);
        }
        for (column, &term) in group.iter().enumerate() {
            solution[term] = rows[column][width];
        }
    }
    Ok(Some(solution))
}

/// Reduced row echelon form in the first `width` columns, each of which
/// must take a pivot: the rank (`width`), or `None` when one does not.
fn reduce(
    rows: &mut [Vec<u64>],
    width: usize,
    modulus: Modulus,
) -> Result<Option<usize>, PolynomialError> {
    for column in 0..width {
        let Some(pivot) = (column..rows.len()).find(|&row| rows[row][column] != 0) else {
            return Ok(None);
        };
        rows.swap(column, pivot);
        let inverse = modulus
            .inverse(rows[column][column])
            .ok_or(PolynomialError::NotInvertible)?;
        for entry in &mut rows[column][column..] {
            *entry = modulus.multiply(*entry, inverse);
        }
        let pivot_row = rows[column].clone();
        for (index, row) in rows.iter_mut().enumerate() {
            let factor = row[column];
            if index == column || factor == 0 {
                continue;
            }
            for (entry, &value) in row[column..].iter_mut().zip(&pivot_row[column..]) {
                *entry = modulus.subtract(*entry, modulus.multiply(factor, value));
            }
        }
    }
    Ok(Some(width))
}

/// Each term's monomial without `x_0` at `beta` (`x_i = beta[i - 1]`).
fn term_values(p: &ModularMultivariate, beta: &[u64], modulus: Modulus) -> Vec<u64> {
    p.terms
        .iter()
        .map(|(exponents, _)| {
            let mut value = 1;
            for (point, &exponent) in beta.iter().zip(&exponents[1..]) {
                if exponent > 0 {
                    value = modulus.multiply(value, modulus.power(*point, u64::from(exponent)));
                }
            }
            value
        })
        .collect()
}

/// From the values at `β^j` to those at `β^(j + 1)`.
fn advance(values: &mut [u64], base: &[u64], modulus: Modulus) {
    for (value, step) in values.iter_mut().zip(base) {
        *value = modulus.multiply(*value, *step);
    }
}

/// `p` in `x_0`, each term's other variables already evaluated.
fn univariate(p: &ModularMultivariate, values: &[u64], modulus: Modulus) -> ModularPolynomial {
    let mut coefficients = vec![0u64; p.degree_in(0) as usize + 1];
    for ((exponents, coefficient), value) in p.terms.iter().zip(values) {
        let slot = &mut coefficients[exponents[0] as usize];
        *slot = modulus.add(*slot, modulus.multiply(*coefficient, *value));
    }
    ModularPolynomial::new(modulus, coefficients)
}

/// The unique solution of the system (rows of `columns` coefficients and
/// a right-hand side), or `None` when it is not determined. An
/// inconsistent system also gives `None`.
fn solve(
    rows: &mut [Vec<u64>],
    columns: usize,
    modulus: Modulus,
    run: &Run,
) -> Result<Option<Vec<u64>>, PolynomialError> {
    let mut rank = 0;
    for column in 0..columns {
        run.check()?;
        let Some(pivot) = (rank..rows.len()).find(|&row| rows[row][column] != 0) else {
            return Ok(None);
        };
        rows.swap(rank, pivot);
        let inverse = modulus
            .inverse(rows[rank][column])
            .ok_or(PolynomialError::NotInvertible)?;
        for entry in &mut rows[rank][column..] {
            *entry = modulus.multiply(*entry, inverse);
        }
        let pivot_row = rows[rank].clone();
        for (index, row) in rows.iter_mut().enumerate() {
            if index == rank {
                continue;
            }
            let factor = row[column];
            if factor == 0 {
                continue;
            }
            for (entry, &value) in row[column..].iter_mut().zip(&pivot_row[column..]) {
                *entry = modulus.subtract(*entry, modulus.multiply(factor, value));
            }
        }
        rank += 1;
    }
    // Rows past the rank must read 0 = 0.
    if rows[rank..].iter().any(|row| row[columns] != 0) {
        return Ok(None);
    }
    Ok(Some(
        rows[..columns].iter().map(|row| row[columns]).collect(),
    ))
}
