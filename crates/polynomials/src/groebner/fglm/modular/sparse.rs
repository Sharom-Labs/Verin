//! The change of order modulo a prime without a matrix of the powers of `t`.
//!
//! Faugère and Mou, "Sparse FGLM algorithms", J. Symbolic Computation 80
//! (2017), section 3: in shape position the basis follows from the numbers
//! `s_j = l(t^j)` and `l(t^j x_i)` for one linear form `l` on the quotient. They
//! cost `2 D` products of a vector with the matrix `T` of the multiplication
//! by `t`, and most columns of `T` are often unit vectors.
//!
//! The least recurrence of `s` (Massey, "Shift-register synthesis and BCH
//! decoding", 1969) is a divisor of the minimal polynomial of `t`. If its
//! degree is the dimension `D`, it is the characteristic polynomial `h`, the
//! powers of `t` span the quotient, and the forms `a -> l(t^j a)` span its dual
//! space. So `x_i = a(t)` holds exactly when `l(t^j x_i) = l(t^j a(t))` for all
//! `j < D`. These Hankel equations are solved in `GF(p)[t]/(h)`: with
//! `Σ_j l(t^j) / t^(j+1) = N / h` the same series for `a(t)` has the numerator
//! `a N mod h`.
//!
//! The inverse of `N` comes with the recurrence. Let `q` be the recurrence
//! before the last change of length, and `e` what it missed then. `q` has
//! `q N / h = P + e / t^D + ...` for a polynomial `P`, so `q N - P h`, a
//! polynomial, is the constant `e`, which is not zero.
//!
//! No step trusts luck: an unfortunate form `l` only gives a recurrence of a
//! lower degree, and then there is no answer.

use verin_execution::Run;
use verin_number_theory::Modulus;

use crate::PolynomialError;

use super::super::super::lifting::word::Field;

/// The nonzero entries of a column.
pub(super) type Column = Vec<(usize, u64)>;

/// How many linear forms to try. A random one fails in one of `p / D` cases.
const FORMS: u64 = 2;

/// For the columns of `T`, the normal forms of the other variables, and the
/// place of the monomial 1: the coefficients of `t^D` and then of each variable
/// as polynomials in `t`, `D` for each of them. `None` if `t` is not in shape
/// position as far as the linear forms can tell. The modulus is a prime
/// below `2^31`.
pub(super) fn image(
    multiply: &[Column],
    variables: &[Column],
    unit: usize,
    modulus: Modulus,
    run: &Run,
) -> Result<Option<Vec<u64>>, PolynomialError> {
    let field = Field::from_modulus(modulus);
    let dimension = multiply.len();
    for number in 1..=FORMS {
        let mut form = linear_form(number, dimension, modulus);
        let mut sequence = Vec::with_capacity(2 * dimension);
        let mut values = vec![Vec::with_capacity(dimension); variables.len()];
        for power in 0..2 * dimension {
            run.check()?;
            sequence.push(form[unit]);
            if power < dimension {
                for (values, variable) in values.iter_mut().zip(variables) {
                    values.push(product(&field, &form, variable));
                }
            }
            if power + 1 < 2 * dimension {
                form = multiply
                    .iter()
                    .map(|column| product(&field, &form, column))
                    .collect();
            }
        }
        let Recurrence { h, before, missed } = recurrence(&sequence, &field, run)?;
        if h.len() != dimension + 1 {
            continue;
        }
        let scale = modulus.inverse(missed).expect("not zero modulo a prime");
        let inverse: Vec<u64> = before.iter().map(|&c| field.reduce(c * scale)).collect();
        let mut image = Vec::with_capacity((1 + variables.len()) * dimension);
        image.extend(h[..dimension].iter().map(|&c| modulus.negate(c)));
        for values in &values {
            run.check()?;
            let numerator = numerator(&h, values, &field);
            image.extend(product_modulo(&numerator, &inverse, &h, &field));
        }
        return Ok(Some(image));
    }
    Ok(None)
}

/// Residues without an expected relation, the same on every run.
fn linear_form(number: u64, dimension: usize, modulus: Modulus) -> Vec<u64> {
    let mut state = number;
    (0..dimension)
        .map(|_| {
            // SplitMix64.
            state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            modulus.reduce(z ^ (z >> 31))
        })
        .collect()
}

fn product(field: &Field, form: &[u64], column: &Column) -> u64 {
    if let [(row, 1)] = column[..] {
        return form[row];
    }
    let terms = column.iter();
    let sum = terms.fold(0, |sum: u128, &(row, value)| {
        sum + u128::from(form[row] * value)
    });
    field.reduce_wide(sum)
}

struct Recurrence {
    h: Vec<u64>,
    /// The one before the last change of length, and what it gave instead of
    /// zero for the term that led to the change.
    before: Vec<u64>,
    missed: u64,
}

/// `h` is the monic polynomial `Σ c_i t^i` of least degree `d` with
/// `Σ_i c_i s_(i+j) = 0` for all `j` with `i + j` in the sequence, the
/// constant first. It is unique if `2 d` is at most the length.
fn recurrence(sequence: &[u64], field: &Field, run: &Run) -> Result<Recurrence, PolynomialError> {
    let modulus = field.modulus;
    let p = modulus.value();
    // `connection[i]` belongs to `s_(k-i)`; the first one is 1.
    let mut connection = vec![1];
    let mut before = vec![1];
    let mut length = 0;
    let mut length_before = 0;
    let mut shift = 1;
    let mut last = 1;
    for k in 0..sequence.len() {
        run.check()?;
        let terms = connection.iter().zip(sequence[..=k].iter().rev());
        let sum = terms.fold(0, |sum: u128, (&c, &s)| sum + u128::from(c * s));
        let difference = field.reduce_wide(sum);
        if difference == 0 {
            shift += 1;
            continue;
        }
        let inverse = modulus.inverse(last).expect("not zero modulo a prime");
        let factor = p - modulus.multiply(difference, inverse);
        let longer = 2 * length <= k;
        let old = longer.then(|| connection.clone());
        if connection.len() < before.len() + shift {
            connection.resize(before.len() + shift, 0);
        }
        for (slot, &entry) in connection[shift..].iter_mut().zip(&before) {
            *slot = field.reduce(*slot + factor * entry);
        }
        match old {
            Some(old) => {
                length_before = length;
                length = k + 1 - length;
                before = old;
                last = difference;
                shift = 1;
            }
            None => shift += 1,
        }
    }
    connection.resize(length + 1, 0);
    connection.reverse();
    before.resize(length_before + 1, 0);
    before.reverse();
    Ok(Recurrence {
        h: connection,
        before,
        missed: last,
    })
}

/// The sum of the products of two rows of residues, up to the shorter one.
fn dot<'a>(
    field: &Field,
    left: impl Iterator<Item = &'a u64>,
    right: impl Iterator<Item = &'a u64>,
) -> u64 {
    field.reduce_wide(
        left.zip(right)
            .fold(0, |sum: u128, (&a, &b)| sum + u128::from(a * b)),
    )
}

/// The polynomial part of `h Σ_j s_j / t^(j+1)`.
fn numerator(h: &[u64], sequence: &[u64], field: &Field) -> Vec<u64> {
    (1..h.len())
        .map(|start| dot(field, h[start..].iter(), sequence.iter()))
        .collect()
}

/// `left * right` modulo the monic `h`, whose degree is the length of `left`
/// and at least that of `right`.
fn product_modulo(left: &[u64], right: &[u64], h: &[u64], field: &Field) -> Vec<u64> {
    let dimension = left.len();
    let coefficient = |power: usize| {
        let first = (power + 1).saturating_sub(right.len());
        let last = power.min(dimension - 1);
        if first > last {
            return 0;
        }
        let right = right[power - last..=power - first].iter().rev();
        dot(field, left[first..=last].iter(), right)
    };
    // `quotient[k]` belongs to `t^k`, found from the highest one down.
    let mut quotient = vec![0; right.len().saturating_sub(1)];
    for k in (0..quotient.len()).rev() {
        // h[dimension - 1], h[dimension - 2], ... meet quotient[k + 1], ...
        let known = dot(field, quotient[k + 1..].iter(), h[..dimension].iter().rev());
        quotient[k] = field.modulus.subtract(coefficient(dimension + k), known);
    }
    (0..dimension)
        .map(|power| {
            let known = dot(field, quotient.iter(), h[..=power].iter().rev());
            field.modulus.subtract(coefficient(power), known)
        })
        .collect()
}
