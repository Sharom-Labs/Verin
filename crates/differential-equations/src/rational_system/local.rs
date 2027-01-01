//! The local exponents of `Y' = A(x) Y` at one point, without a cyclic
//! vector: for each slope `s`, a polynomial that has among its roots every
//! `c` with which a solution `exp(-(c/s) τ⁻ˢ + …)(…)` can begin.
//!
//! With a local coordinate `τ`, `δ = τ d/dτ`, and `φ = τˢ δ`, the system is
//! `n` rows `Σₖ τᵏ rₖ(φ) Y = 0`, each `rₖ` a row of polynomials in `φ`.
//! Divided by powers of `τ`, every row has `r₀ ≠ 0`. On a solution that
//! begins with `c`, the lowest terms give `r₀(c) Y₀ = 0` for a nonzero
//! vector `Y₀`, for all rows at once, so that `c` is a root of the
//! determinant of the rows `r₀`. Where that is zero as a polynomial, a
//! combination `Σ vᵢ(φ) rowᵢ` loses its lowest terms and replaces one of
//! its rows. Left multiplication by `vᵢ ≠ 0` only adds solutions, so every
//! one of the system is still one of the rows, and the sum of the orders
//! of the rows grows, which Dieudonné's determinant of the system bounds.
//!
//! This is what super-irreducible and simple forms of the matrix are for
//! (M. A. Barkatou, On rational solutions of systems of linear differential
//! equations, J. Symbolic Computation 28 (1999), 547-567), reached by the
//! elimination of S. A. Abramov, EG-eliminations, J. Difference Equations
//! and Applications 5 (1999), 393-433, in place of Moser's reduction. The
//! determinant can have more roots than a simple form gives; each of them
//! costs a search, and none loses a solution.

use verin_kernel::Error;

use crate::field::{ConstantField, Field, Fraction, FunctionField, roots};
use crate::linear_algebra;
use crate::operator::{Exponent, LocalExponents};
use crate::polynomial::{self, Polynomial};

/// The most eliminations for one determinant, for each row.
const ELIMINATIONS: usize = 64;

/// `Σₖ τᵏ rₖ(φ)`: the entry `[k][j]` is the polynomial in `φ` at `τᵏ` for
/// the component `j`.
type Row<E> = Vec<Vec<Polynomial<E>>>;

/// The exponents at `τ = 0` of `δ Y = matrix(τ) Y`. `None` when the
/// elimination passed its limit.
pub fn exponents_of_system<K: ConstantField>(
    k: &K,
    matrix: &[Vec<Fraction<K::Element>>],
) -> Result<Option<LocalExponents<K::Element>>, Error> {
    let f = FunctionField::new(k);
    let mut found = LocalExponents {
        exponents: Vec::new(),
        outside_field: false,
    };
    let complete = collect(&f, matrix, i64::MAX, &[], &mut found)?;
    Ok(complete.then_some(found))
}

/// Adds the exponents whose irregular part has an order below `bound`,
/// each with `above`, which was already subtracted from the matrix.
fn collect<K: ConstantField>(
    f: &FunctionField<'_, K>,
    matrix: &[Vec<Fraction<K::Element>>],
    bound: i64,
    above: &[(i64, K::Element)],
    found: &mut LocalExponents<K::Element>,
) -> Result<bool, Error> {
    let k = f.constants;
    f.check()?;
    // No solution has a slope above the order of the pole.
    let mut rank: i64 = 0;
    for entry in matrix.iter().flatten().filter(|entry| !f.is_zero(entry)) {
        rank = rank.max(-order_at_zero(k, entry));
    }
    for slope in (1..=rank.min(bound.saturating_sub(1))).rev() {
        let Some(polynomial) = leading_polynomial(f, matrix, slope as usize)? else {
            return Ok(false);
        };
        let (values, others) = roots(k, &polynomial)?;
        found.outside_field |= others;
        for value in values.iter().filter(|value| !k.is_zero(value)) {
            let turn = f.fraction(
                &Polynomial::constant(k, k.negate(value)?),
                &Polynomial::monomial(k, k.one(), slope as usize),
            )?;
            let mut shifted = matrix.to_vec();
            for (index, row) in shifted.iter_mut().enumerate() {
                row[index] = f.add(&row[index], &turn)?;
            }
            let mut above = above.to_vec();
            above.push((slope, value.clone()));
            if !collect(f, &shifted, slope, &above, found)? {
                return Ok(false);
            }
        }
    }
    let Some(indicial) = leading_polynomial(f, matrix, 0)? else {
        return Ok(false);
    };
    let (powers, others) = roots(k, &indicial)?;
    found.outside_field |= others;
    let length = above.iter().map(|(slope, _)| *slope).max().unwrap_or(0) as usize;
    let mut irregular = vec![k.zero(); length];
    for (slope, value) in above {
        irregular[*slope as usize - 1] = value.clone();
    }
    for power in powers {
        let exponent = Exponent {
            irregular: irregular.clone(),
            power,
        };
        if !found.exponents.contains(&exponent) {
            found.exponents.push(exponent);
        }
    }
    Ok(true)
}

/// The order at zero of a nonzero `a`.
fn order_at_zero<K: Field>(k: &K, a: &Fraction<K::Element>) -> i64 {
    let lowest = |p: &Polynomial<K::Element>| {
        p.coefficients()
            .iter()
            .position(|c| !k.is_zero(c))
            .unwrap_or(0) as i64
    };
    lowest(&a.numerator) - lowest(&a.denominator)
}

/// A nonzero polynomial whose roots include the first coefficient `c` of
/// every solution with `φ Y = c Y + …`, `φ = τ^slope δ`. For the slope 0
/// these are the orders of the solutions. `None` at the limit.
pub fn leading_polynomial<K: ConstantField>(
    f: &FunctionField<'_, K>,
    matrix: &[Vec<Fraction<K::Element>>],
    slope: usize,
) -> Result<Option<Polynomial<K::Element>>, Error> {
    let k = f.constants;
    let size = matrix.len();
    let mut rows = Vec::with_capacity(size);
    for (index, entries) in matrix.iter().enumerate() {
        rows.push(normalized(row_of(f, entries, index, slope)?)?);
    }
    for _ in 0..=ELIMINATIONS * size {
        f.check()?;
        let leading: Vec<Vec<Fraction<K::Element>>> = rows
            .iter()
            .map(|row| row[0].iter().map(|p| f.polynomial(p)).collect())
            .collect();
        let determinant = linear_algebra::determinant(f, leading.clone())?;
        if !f.is_zero(&determinant) {
            return Ok(Some(determinant.numerator));
        }
        let transposed = (0..size)
            .map(|column| leading.iter().map(|row| row[column].clone()).collect())
            .collect();
        let relations = linear_algebra::null_space(f, transposed, size)?;
        let Some(relation) = relations.first() else {
            return Err(crate::internal("a singular matrix without a relation"));
        };
        let weights = cleared(f, relation)?;
        // A constant weight changes nothing but the form of the rows.
        let Some((replaced, _)) = weights
            .iter()
            .enumerate()
            .filter(|(_, weight)| !weight.is_zero())
            .min_by_key(|(_, weight)| weight.degree_or_zero())
        else {
            return Err(crate::internal("a relation without weights"));
        };
        let mut sum: Row<K::Element> = Vec::new();
        for (weight, row) in weights.iter().zip(&rows) {
            if !weight.is_zero() {
                sum = add_rows(k, sum, multiply_left(k, weight, row, slope)?)?;
            }
        }
        rows[replaced] = normalized(sum)?;
    }
    Ok(None)
}

/// The equation `q (φ - τ^slope matrix) Y = 0` of one component, with the
/// least common denominator `q`.
fn row_of<K: Field>(
    f: &FunctionField<'_, K>,
    entries: &[Fraction<K::Element>],
    index: usize,
    slope: usize,
) -> Result<Row<K::Element>, Error> {
    let k = f.constants;
    let raise = f.polynomial(&Polynomial::monomial(k, k.one(), slope));
    let mut scaled = Vec::with_capacity(entries.len());
    let mut common = Polynomial::constant(k, k.one());
    for entry in entries {
        let entry = f.multiply(entry, &raise)?;
        common = polynomial::least_common_multiple(k, &common, &entry.denominator)?;
        scaled.push(entry);
    }
    let mut row: Row<K::Element> = Vec::new();
    let mut put = |power: usize, column: usize, p: Polynomial<K::Element>| -> Result<(), Error> {
        while row.len() <= power {
            row.push(vec![Polynomial::zero(); entries.len()]);
        }
        row[power][column] = polynomial::add(k, &row[power][column], &p)?;
        Ok(())
    };
    for (column, entry) in scaled.iter().enumerate() {
        let (scale, _) = polynomial::divide_with_remainder(k, &common, &entry.denominator)?;
        let whole = polynomial::multiply(k, &entry.numerator, &scale)?;
        for (power, c) in whole.coefficients().iter().enumerate() {
            put(power, column, Polynomial::constant(k, k.negate(c)?))?;
        }
    }
    for (power, c) in common.coefficients().iter().enumerate() {
        put(power, index, Polynomial::monomial(k, c.clone(), 1))?;
    }
    Ok(row)
}

/// The row divided by the power of `τ` that makes its first entry nonzero.
fn normalized<E: Clone + PartialEq + std::fmt::Debug>(row: Row<E>) -> Result<Row<E>, Error> {
    let first = row
        .iter()
        .position(|entries| entries.iter().any(|p| !p.is_zero()))
        .ok_or_else(|| crate::internal("the rows of a system are dependent"))?;
    Ok(row.into_iter().skip(first).collect())
}

/// `v(φ) · row`, by `φ τᵏ = τᵏ (φ + k τ^slope)`.
fn multiply_left<K: Field>(
    k: &K,
    v: &Polynomial<K::Element>,
    row: &Row<K::Element>,
    slope: usize,
) -> Result<Row<K::Element>, Error> {
    let phi = Polynomial::monomial(k, k.one(), 1);
    let mut product: Row<K::Element> = Vec::new();
    for c in v.coefficients().iter().rev() {
        k.check()?;
        let mut next: Row<K::Element> = Vec::with_capacity(product.len() + slope);
        for entries in &product {
            next.push(
                entries
                    .iter()
                    .map(|p| polynomial::multiply(k, p, &phi))
                    .collect::<Result<_, _>>()?,
            );
        }
        let mut turned: Row<K::Element> = vec![vec![Polynomial::zero(); columns(row)]; slope];
        for (power, entries) in product.iter().enumerate() {
            let times = k.integer(power as i64)?;
            turned.push(
                entries
                    .iter()
                    .map(|p| polynomial::scale(k, p, &times))
                    .collect::<Result<_, _>>()?,
            );
        }
        let scaled = row
            .iter()
            .map(|entries| {
                entries
                    .iter()
                    .map(|p| polynomial::scale(k, p, c))
                    .collect::<Result<Vec<_>, _>>()
            })
            .collect::<Result<Vec<_>, _>>()?;
        product = add_rows(k, add_rows(k, next, turned)?, scaled)?;
    }
    Ok(product)
}

fn columns<E>(row: &Row<E>) -> usize {
    row.first().map_or(0, Vec::len)
}

fn add_rows<K: Field>(
    k: &K,
    a: Row<K::Element>,
    b: Row<K::Element>,
) -> Result<Row<K::Element>, Error> {
    let (mut long, short) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    for (entries, others) in long.iter_mut().zip(&short) {
        for (entry, other) in entries.iter_mut().zip(others) {
            *entry = polynomial::add(k, entry, other)?;
        }
    }
    Ok(long)
}

/// A multiple of `vector` with polynomial entries without a common factor.
pub(super) fn cleared<K: Field>(
    f: &FunctionField<'_, K>,
    vector: &[Fraction<K::Element>],
) -> Result<Vec<Polynomial<K::Element>>, Error> {
    let k = f.constants;
    let mut common = Polynomial::constant(k, k.one());
    for entry in vector {
        common = polynomial::least_common_multiple(k, &common, &entry.denominator)?;
    }
    let mut whole = Vec::with_capacity(vector.len());
    let mut content = Polynomial::zero();
    for entry in vector {
        let (scale, _) = polynomial::divide_with_remainder(k, &common, &entry.denominator)?;
        let p = polynomial::multiply(k, &entry.numerator, &scale)?;
        content = polynomial::gcd(k, &content, &p)?;
        whole.push(p);
    }
    if content.degree_or_zero() > 0 {
        for p in &mut whole {
            *p = polynomial::divide_with_remainder(k, p, &content)?.0;
        }
    }
    Ok(whole)
}
