//! Full-rank `K[x]`-modules in `K(x)ⁿ`, given by the columns of a matrix
//! over `K[x]`: the Hermite form, which is unique, and a basis reduced at
//! infinity, which shows the module's elements of bounded degree.

use crate::error::{Error, Result};
use crate::field::Field;
use crate::linear;
use crate::polynomial::{self, Polynomial, extended_gcd};

/// The coordinates of one element.
pub type Coordinates<E> = Vec<Polynomial<E>>;

/// The Hermite form of the module spanned by `columns`, each of length
/// `size`, together with `modulus · K[x]^size`: `size` columns, the one with
/// index `j` ending in a monic entry in row `j`, and every entry to the
/// right of that one of smaller degree. `modulus` is nonzero.
///
/// Every entry is reduced modulo `modulus` on the way, which keeps degrees
/// below its degree and the coefficients small (Domich, Kannan, and Trotter
/// 1987, over the integers).
pub(crate) fn hermite_form_modulo<K: Field>(
    k: &K,
    columns: &[Coordinates<K::Element>],
    size: usize,
    modulus: &Polynomial<K::Element>,
) -> Result<Vec<Coordinates<K::Element>>> {
    let modulus = polynomial::monic(k, modulus)?;
    let mut open = Vec::with_capacity(columns.len());
    for column in columns {
        keep_nonzero(&mut open, reduce(k, column, &modulus)?);
    }
    let mut form = Vec::with_capacity(size);
    for row in (0..size).rev() {
        // The pivot starts as the column `modulus · e_row`, and takes in the
        // entries of the other columns in this row one at a time.
        let mut pivot = vec![Polynomial::zero(); size];
        pivot[row] = modulus.clone();
        let mut rest = Vec::with_capacity(open.len());
        for mut column in open {
            k.run().check()?;
            if column[row].is_zero() {
                rest.push(column);
                continue;
            }
            let [common, s, t] = extended_gcd(k, &pivot[row], &column[row])?;
            let to_column = polynomial::divide_exact(k, &column[row], &common)?;
            let to_pivot = polynomial::divide_exact(k, &pivot[row], &common)?;
            // The matrix with rows (s, −to_column) and (t, to_pivot) has
            // determinant 1, so the span stays the same.
            let next = combine(k, (&s, &pivot), (&t, &column), &modulus)?;
            let minus = polynomial::negate(k, &to_column)?;
            column = combine(k, (&to_pivot, &column), (&minus, &pivot), &modulus)?;
            column[row] = Polynomial::zero();
            pivot = next;
            pivot[row] = common;
            keep_nonzero(&mut rest, column);
        }
        // Reducing modulo `modulus` hides one relation: the multiple of the
        // pivot that vanishes in this row.
        let multiple = polynomial::divide_exact(k, &modulus, &pivot[row])?;
        if !multiple.is_constant() {
            let zero = Polynomial::zero();
            let mut hidden = combine(k, (&multiple, &pivot), (&zero, &pivot), &modulus)?;
            hidden[row] = Polynomial::zero();
            keep_nonzero(&mut rest, hidden);
        }
        form.push(pivot);
        open = rest;
    }
    form.reverse();
    for index in 1..size {
        for row in (0..index).rev() {
            let (done, current) = form.split_at_mut(index);
            let column = &mut current[0];
            let (quotient, _) =
                polynomial::divide_with_remainder(k, &column[row], &done[row][row])?;
            if quotient.is_zero() {
                continue;
            }
            for (entry, other) in column.iter_mut().zip(&done[row]).take(row + 1) {
                let product = polynomial::multiply(k, &quotient, other)?;
                *entry = polynomial::subtract(k, entry, &product)?;
            }
        }
    }
    Ok(form)
}

fn keep_nonzero<E: Clone + PartialEq + std::fmt::Debug>(
    columns: &mut Vec<Coordinates<E>>,
    column: Coordinates<E>,
) {
    if column.iter().any(|entry| !entry.is_zero()) {
        columns.push(column);
    }
}

/// Every entry modulo `modulus`.
pub(crate) fn reduce<K: Field>(
    k: &K,
    column: &[Polynomial<K::Element>],
    modulus: &Polynomial<K::Element>,
) -> Result<Coordinates<K::Element>> {
    column
        .iter()
        .map(|entry| polynomial::remainder(k, entry, modulus))
        .collect()
}

/// A factor and the column it multiplies.
type Multiple<'a, E> = (&'a Polynomial<E>, &'a Coordinates<E>);

/// The sum of two multiples, modulo `modulus`.
fn combine<K: Field>(
    k: &K,
    (s, a): Multiple<'_, K::Element>,
    (t, b): Multiple<'_, K::Element>,
    modulus: &Polynomial<K::Element>,
) -> Result<Coordinates<K::Element>> {
    let mut result = Vec::with_capacity(a.len());
    for (x, y) in a.iter().zip(b) {
        let sum = polynomial::add(
            k,
            &polynomial::multiply(k, s, x)?,
            &polynomial::multiply(k, t, y)?,
        )?;
        result.push(polynomial::remainder(k, &sum, modulus)?);
    }
    Ok(result)
}

/// The inverse of a triangular Hermite form times its determinant: column
/// `j` of the result solves `form · v = determinant · e_j`.
fn scaled_inverse<K: Field>(
    k: &K,
    form: &[Coordinates<K::Element>],
    determinant: &Polynomial<K::Element>,
) -> Result<Vec<Coordinates<K::Element>>> {
    let size = form.len();
    let mut inverse = Vec::with_capacity(size);
    for j in 0..size {
        let mut solution = vec![Polynomial::zero(); size];
        for row in (0..=j).rev() {
            let mut value = if row == j {
                determinant.clone()
            } else {
                Polynomial::zero()
            };
            for later in row + 1..=j {
                let product = polynomial::multiply(k, &form[later][row], &solution[later])?;
                value = polynomial::subtract(k, &value, &product)?;
            }
            solution[row] = polynomial::divide_exact(k, &value, &form[row][row])?;
        }
        inverse.push(solution);
    }
    Ok(inverse)
}

/// A basis of a lattice times a polynomial, and that polynomial.
type ScaledLattice<E> = (Vec<Coordinates<E>>, Polynomial<E>);

/// The lattice `{ v | rows · v is a polynomial vector }`, as the Hermite form
/// of its multiple by the second value. The span of the rows must contain
/// `modulus · K[x]^size`, and the lattice then contains `K[x]^size`.
///
/// With the Hermite form `H` of the rows, these are the columns of `H⁻¹`.
pub(crate) fn polynomial_preimage<K: Field>(
    k: &K,
    rows: &[Coordinates<K::Element>],
    size: usize,
    modulus: &Polynomial<K::Element>,
) -> Result<ScaledLattice<K::Element>> {
    let form = hermite_form_modulo(k, rows, size, modulus)?;
    let determinant = determinant(k, &form)?;
    // `form[i]` is a row of H with zeros after its entry i. The columns of
    // Hᵀ⁻¹ solve `Hᵀ v = e`; H⁻¹ is the transpose of that matrix.
    let columns = linear::transpose(&scaled_inverse(k, &form, &determinant)?);
    let preimage = hermite_form_modulo(k, &columns, size, &determinant)?;
    Ok((preimage, determinant))
}

/// The product of the diagonal.
fn determinant<K: Field>(
    k: &K,
    form: &[Coordinates<K::Element>],
) -> Result<Polynomial<K::Element>> {
    let mut product = Polynomial::one(k);
    for (j, column) in form.iter().enumerate() {
        product = polynomial::multiply(k, &product, &column[j])?;
    }
    Ok(product)
}

/// A basis element with its degree, `max (deg entry + shift)`.
pub(crate) struct Reduced<E> {
    pub(crate) degree: i64,
    pub(crate) column: Coordinates<E>,
}

/// The degree of a nonzero column and the last row that attains it.
fn leading_row<E: Clone + PartialEq + std::fmt::Debug>(
    column: &[Polynomial<E>],
    shifts: &[i64],
) -> Result<(i64, usize)> {
    column
        .iter()
        .zip(shifts)
        .enumerate()
        .filter_map(|(row, (entry, shift))| Some((entry.degree()? as i64 + shift, row)))
        .max()
        .ok_or(Error::Internal("a basis has a zero element"))
}

/// Mulders and Storjohann's weak Popov form with row shifts: the last rows
/// attaining the degrees are all different. Then no cancellation of leading
/// terms is possible: `deg Σ pⱼ bⱼ = max (deg pⱼ + deg bⱼ)`.
///
/// `columns` must be linearly independent. Each step lowers the degree of a
/// column, or keeps it and moves its leading row up, so this ends.
pub(crate) fn reduce_at_infinity<K: Field>(
    k: &K,
    mut columns: Vec<Coordinates<K::Element>>,
    shifts: &[i64],
) -> Result<Vec<Reduced<K::Element>>> {
    let mut leads = Vec::with_capacity(columns.len());
    for column in &columns {
        leads.push(leading_row(column, shifts)?);
    }
    while let Some((low, high)) = same_row(&leads) {
        k.run().check()?;
        let row = leads[low].1;
        let factor = k.divide(
            &columns[high][row].leading_coefficient(k),
            &columns[low][row].leading_coefficient(k),
        )?;
        let shift = usize::try_from(leads[high].0 - leads[low].0)
            .map_err(|_| Error::Internal("degrees are out of order"))?;
        let multiple = Polynomial::monomial(k, factor, shift);
        let lower = columns[low].clone();
        for (entry, other) in columns[high].iter_mut().zip(&lower) {
            *entry = polynomial::subtract(k, entry, &polynomial::multiply(k, &multiple, other)?)?;
        }
        leads[high] = leading_row(&columns[high], shifts)?;
    }
    Ok(columns
        .into_iter()
        .zip(leads)
        .map(|(column, (degree, _))| Reduced { degree, column })
        .collect())
}

/// Two columns with the same leading row, the one of lower degree first.
fn same_row(leads: &[(i64, usize)]) -> Option<(usize, usize)> {
    for (second, b) in leads.iter().enumerate() {
        for (first, a) in leads[..second].iter().enumerate() {
            if a.1 == b.1 {
                return Some(if a.0 <= b.0 {
                    (first, second)
                } else {
                    (second, first)
                });
            }
        }
    }
    None
}
