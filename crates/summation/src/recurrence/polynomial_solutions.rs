//! The polynomial solutions of `Σ aᵢ(n) y(n+i) = Σ cⱼ gⱼ(n)` with constants
//! `cⱼ`.
//!
//! In powers of the difference `Δ = S - 1` the operator is `Σ bⱼ(n) Δʲ`, and
//! `Δʲ nᵈ = d(d-1)⋯(d-j+1) nᵈ⁻ʲ + …`, so the largest `deg bⱼ - j` says how
//! much the operator changes the degree, and a polynomial in `d` says for
//! which degrees the change is larger.
//!
//! S. A. Abramov, Problems of computer algebra involved in the search for
//! polynomial solutions of linear differential and difference equations,
//! Moscow Univ. Comput. Math. Cybernet. 3 (1989), 63-68; M. Petkovšek,
//! Hypergeometric solutions of linear recurrences with polynomial
//! coefficients, J. Symbolic Computation 14 (1992), 243-264.

use verin_kernel::Error;

use super::ORDER;
use crate::field::{ConstantField, Field, integer_roots};
use crate::linear_algebra;
use crate::polynomial::{self, Polynomial};

/// The highest degree for which undetermined coefficients are solved.
pub const DEGREE: i64 = 300;

/// Every pair `(y, c)` with `L y = Σ cⱼ gⱼ`.
#[derive(Clone, Debug)]
pub struct PolynomialSolutions<E> {
    /// A basis of the pairs, as a vector space over the constants.
    pub basis: Vec<(Polynomial<E>, Vec<E>)>,
    /// A solution could have a degree above [`DEGREE`]; the basis then
    /// covers only those below it.
    pub truncated: bool,
}

/// `d (d-1) ⋯ (d-j+1)` as a polynomial in `d`.
fn falling_factorial<K: Field>(k: &K, j: usize) -> Result<Polynomial<K::Element>, Error> {
    let mut product = Polynomial::constant(k, k.one());
    for i in 0..j {
        let factor = Polynomial::new(k, vec![k.integer(-(i as i64))?, k.one()]);
        product = polynomial::multiply(k, &product, &factor)?;
    }
    Ok(product)
}

/// The coefficients `bⱼ = Σᵢ C(i, j) aᵢ` in powers of the difference.
fn in_differences<K: Field>(
    k: &K,
    coefficients: &[Polynomial<K::Element>],
) -> Result<Vec<Polynomial<K::Element>>, Error> {
    let mut found = vec![Polynomial::zero(); coefficients.len()];
    // Row i of Pascal's triangle; the order is at most ORDER.
    let mut binomials: Vec<i64> = vec![1];
    for a in coefficients {
        for (slot, c) in found.iter_mut().zip(&binomials) {
            *slot = polynomial::add(k, slot, &polynomial::scale(k, a, &k.integer(*c)?)?)?;
        }
        let mut next = vec![1; binomials.len() + 1];
        for index in 1..binomials.len() {
            next[index] = binomials[index - 1] + binomials[index];
        }
        binomials = next;
    }
    Ok(found)
}

/// A bound for the degree of a solution, or `None` when only zero is left.
fn degree_bound<K: ConstantField>(
    k: &K,
    coefficients: &[Polynomial<K::Element>],
    right_degree: Option<i64>,
) -> Result<Option<i64>, Error> {
    let differences = in_differences(k, coefficients)?;
    let gain = differences
        .iter()
        .enumerate()
        .filter_map(|(j, b)| Some(b.degree()? as i64 - j as i64))
        .max()
        .ok_or_else(|| crate::internal("the zero operator has no degree bound"))?;
    let mut indicial = Polynomial::zero();
    for (j, b) in differences.iter().enumerate() {
        if b.degree().map(|degree| degree as i64 - j as i64) == Some(gain) {
            let term = polynomial::scale(k, &falling_factorial(k, j)?, &b.leading_coefficient(k))?;
            indicial = polynomial::add(k, &indicial, &term)?;
        }
    }
    // For a degree d with d + gain < 0 the falling factorials vanish, so
    // such degrees are among these roots too.
    let own = integer_roots(k, &indicial)?
        .into_iter()
        .filter(|root| *root >= 0)
        .max();
    let reached = right_degree
        .map(|degree| degree - gain)
        .filter(|degree| *degree >= 0);
    Ok(own.max(reached))
}

/// All solutions for the operator with these coefficients, `a₀` first and
/// not all zero, and polynomial right sides.
pub fn polynomial_solutions<K: ConstantField>(
    k: &K,
    coefficients: &[Polynomial<K::Element>],
    right: &[Polynomial<K::Element>],
) -> Result<PolynomialSolutions<K::Element>, Error> {
    if coefficients.len() > ORDER + 1 {
        return Ok(PolynomialSolutions {
            basis: Vec::new(),
            truncated: true,
        });
    }
    let right_degree = right
        .iter()
        .filter_map(|g| g.degree().map(|degree| degree as i64))
        .max();
    let bound = degree_bound(k, coefficients, right_degree)?;
    let truncated = bound.is_some_and(|bound| bound > DEGREE);
    // Without a possible degree only y = 0 is left, which can still have
    // constants with Σ cⱼ gⱼ = 0.
    let unknowns = bound.map_or(0, |bound| bound.clamp(-1, DEGREE) + 1) as usize;

    // The columns are L(nᵈ) and -gⱼ.
    let mut columns = Vec::with_capacity(unknowns + right.len());
    let mut steps = Vec::with_capacity(coefficients.len());
    for index in 0..coefficients.len() {
        steps.push(Polynomial::new(k, vec![k.integer(index as i64)?, k.one()]));
    }
    let mut images = coefficients.to_vec();
    for degree in 0..unknowns {
        k.check()?;
        let mut sum = Polynomial::zero();
        for image in &images {
            sum = polynomial::add(k, &sum, image)?;
        }
        columns.push(sum);
        if degree + 1 < unknowns {
            for (image, step) in images.iter_mut().zip(&steps) {
                *image = polynomial::multiply(k, image, step)?;
            }
        }
    }
    for g in right {
        columns.push(polynomial::negate(k, g)?);
    }
    let height = columns
        .iter()
        .map(|column| column.coefficients().len())
        .max()
        .unwrap_or(0);
    let rows = (0..height)
        .map(|power| {
            columns
                .iter()
                .map(|column| column.coefficient(k, power))
                .collect()
        })
        .collect();
    let mut basis = Vec::new();
    for vector in linear_algebra::null_space(k, rows, columns.len())? {
        let (own, constants) = vector.split_at(unknowns);
        basis.push((Polynomial::new(k, own.to_vec()), constants.to_vec()));
    }
    Ok(PolynomialSolutions { basis, truncated })
}
