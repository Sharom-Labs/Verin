//! `y' = A y` for a constant matrix `A`, as data over the field of its
//! entries.

use verin_kernel::Error;

use crate::field::{ConstantField, ExtensionField, Field};
use crate::linear_algebra;
use crate::polynomial::Polynomial;

pub type Matrix<E> = Vec<Vec<E>>;

/// The solution `exp(t x) Σⱼ xʲ vⱼ(t)` for every root `t` of `factor`. The
/// entries of `vectors[j]` are polynomials in `t` modulo `factor`.
#[derive(Clone, Debug)]
pub struct SystemSolution<E> {
    /// The index of the irreducible factor of the characteristic
    /// polynomial.
    pub factor: usize,
    pub vectors: Vec<Vec<Polynomial<E>>>,
}

/// The characteristic polynomial `det(t - A)`, by Faddeev and LeVerrier.
pub fn characteristic_polynomial<K: Field>(
    k: &K,
    a: &Matrix<K::Element>,
) -> Result<Polynomial<K::Element>, Error> {
    let n = a.len();
    let mut coefficients = vec![k.zero(); n + 1];
    coefficients[n] = k.one();
    // M₁ = 1, c₍ₙ₋ₛ₎ = -tr(A Mₛ)/s, Mₛ₊₁ = A Mₛ + c₍ₙ₋ₛ₎.
    let mut m = identity(k, n);
    for step in 1..=n {
        k.check()?;
        let mut product = multiply(k, a, &m)?;
        let mut trace = k.zero();
        for (index, row) in product.iter().enumerate() {
            trace = k.add(&trace, &row[index])?;
        }
        let c = k.multiply(&trace, &k.ratio(-1, step as i64)?)?;
        for (index, row) in product.iter_mut().enumerate() {
            row[index] = k.add(&row[index], &c)?;
        }
        coefficients[n - step] = c;
        m = product;
    }
    Ok(Polynomial::new(k, coefficients))
}

fn identity<K: Field>(k: &K, n: usize) -> Matrix<K::Element> {
    let mut m = vec![vec![k.zero(); n]; n];
    for (index, row) in m.iter_mut().enumerate() {
        row[index] = k.one();
    }
    m
}

fn multiply<K: Field>(
    k: &K,
    a: &Matrix<K::Element>,
    b: &Matrix<K::Element>,
) -> Result<Matrix<K::Element>, Error> {
    a.iter()
        .map(|row| {
            (0..b.first().map_or(0, Vec::len))
                .map(|column| {
                    let mut sum = k.zero();
                    for (entry, other) in row.iter().zip(b) {
                        sum = k.add(&sum, &k.multiply(entry, &other[column])?)?;
                    }
                    Ok(sum)
                })
                .collect()
        })
        .collect()
}

/// A basis of all solutions, for the irreducible `factors` of the
/// characteristic polynomial with their multiplicities.
///
/// The generalized eigenvectors `v` of `t` are the null space of
/// `(A - t)ᵐ`, and `exp(A x) v = exp(t x) Σⱼ (xʲ/j!) (A - t)ʲ v`.
pub fn solutions<K: ConstantField>(
    k: &K,
    a: &Matrix<K::Element>,
    factors: &[(Polynomial<K::Element>, usize)],
) -> Result<Vec<SystemSolution<K::Element>>, Error> {
    let n = a.len();
    let mut found = Vec::new();
    for (index, (factor, multiplicity)) in factors.iter().enumerate() {
        let extension = ExtensionField::new(k, factor)?;
        let root = extension.generator()?;
        let mut shifted = Vec::with_capacity(n);
        for (i, row) in a.iter().enumerate() {
            let mut entries = Vec::with_capacity(n);
            for (j, entry) in row.iter().enumerate() {
                let entry = extension.embed(entry);
                entries.push(if i == j {
                    extension.subtract(&entry, &root)?
                } else {
                    entry
                });
            }
            shifted.push(entries);
        }
        let mut power = shifted.clone();
        for _ in 1..*multiplicity {
            power = multiply(&extension, &power, &shifted)?;
        }
        for vector in linear_algebra::null_space(&extension, power, n)? {
            let mut vectors = vec![vector];
            for step in 1..*multiplicity {
                let last: Matrix<_> = vectors[step - 1]
                    .iter()
                    .map(|entry| vec![entry.clone()])
                    .collect();
                let share = extension.ratio(1, step as i64)?;
                let next = multiply(&extension, &shifted, &last)?
                    .into_iter()
                    .flatten()
                    .map(|entry| extension.multiply(&entry, &share))
                    .collect::<Result<Vec<_>, _>>()?;
                if next.iter().all(Polynomial::is_zero) {
                    break;
                }
                vectors.push(next);
            }
            found.push(SystemSolution {
                factor: index,
                vectors,
            });
        }
    }
    Ok(found)
}

/// Whether `p(A) = 0`, which Cayley and Hamilton say of the characteristic
/// polynomial.
pub fn annihilates<K: Field>(
    k: &K,
    p: &Polynomial<K::Element>,
    a: &Matrix<K::Element>,
) -> Result<bool, Error> {
    let mut value = vec![vec![k.zero(); a.len()]; a.len()];
    for c in p.coefficients().iter().rev() {
        value = multiply(k, &value, a)?;
        for (index, row) in value.iter_mut().enumerate() {
            row[index] = k.add(&row[index], c)?;
        }
    }
    Ok(value.iter().flatten().all(|entry| k.is_zero(entry)))
}
