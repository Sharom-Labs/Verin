//! The integral closure of `K[x]` in a function field, from any order, by
//! the Round 2 algorithm (Zassenhaus; Ford 1978; Trager 1984, chapter 2;
//! Cohen 1993, section 6.1).
//!
//! An order is given as a [`FunctionField`] whose basis is only that of a
//! ring, and whose degrees at infinity are not used.

use crate::error::{Error, Result};
use crate::field::Field;
use crate::function_field::{FunctionField, lowest_terms};
use crate::lattice::{self, Coordinates};
use crate::linear;
use crate::polynomial::{self, Polynomial};

/// A basis `columns[j] / denominator` in the coordinates of another one.
#[derive(Clone)]
pub(crate) struct Basis<E> {
    pub(crate) columns: Vec<Coordinates<E>>,
    pub(crate) denominator: Polynomial<E>,
}

/// A basis of the integral closure in the coordinates of `order`, whose
/// discriminant must not be zero.
///
/// Let `q` be the product of the primes whose square divides the
/// discriminant. An order `R` is maximal at them exactly when the ring
/// `(J : J) = { z | z J ⊆ J }` of the radical `J` of `q R` is `R` itself;
/// otherwise that is a larger order. In characteristic zero
/// `J = { v | Tr(v R) ⊆ q K[x] }`, as the trace form of a product of field
/// extensions is not degenerate, and vanishes on nilpotent elements.
pub(crate) fn integral_closure<K: Field>(order: &FunctionField<K>) -> Result<Basis<K::Element>> {
    let k = order.constants();
    let size = order.degree();
    let mut current = order.clone();
    let mut basis = Basis {
        columns: (0..size).map(|j| order.basis_coordinates(j)).collect(),
        denominator: Polynomial::one(k),
    };
    loop {
        k.run().check()?;
        let discriminant = current.discriminant()?;
        if discriminant.is_zero() {
            return Err(Error::InvalidInput("an order has discriminant zero"));
        }
        let mut modulus = Polynomial::one(k);
        for factor in polynomial::square_free(k, &discriminant)?.iter().skip(1) {
            modulus = polynomial::multiply(k, &modulus, factor)?;
        }
        if modulus.is_constant() {
            return Ok(basis);
        }
        let Some(larger) = ring_of_radical(&current, &modulus)? else {
            return Ok(basis);
        };
        basis = composed(k, &basis, &larger)?;
        current = rebased(&current, &larger, vec![0; size])?;
    }
}

/// `(J : J)` for the radical `J` of `modulus`; `None` when that is the
/// order itself.
fn ring_of_radical<K: Field>(
    order: &FunctionField<K>,
    modulus: &Polynomial<K::Element>,
) -> Result<Option<Basis<K::Element>>> {
    let k = order.constants();
    let size = order.degree();
    // J = q { w | T w and q w are polynomial } for the trace matrix T.
    let (preimage, determinant) =
        lattice::polynomial_preimage(k, &order.trace_matrix()?, size, modulus)?;
    let mut radical = Vec::with_capacity(size);
    for column in &preimage {
        let mut entries = Vec::with_capacity(size);
        for entry in column {
            let scaled = polynomial::multiply(k, entry, modulus)?;
            entries.push(polynomial::divide_exact(k, &scaled, &determinant)?);
        }
        radical.push(entries);
    }
    // z J ⊆ J says that J⁻¹ A z is polynomial for the matrix A of the
    // multiplication by each element of a basis of J.
    let inverse = linear::inverse(k, &linear::transpose(&radical))?
        .ok_or(Error::Internal("a radical does not have full rank"))?;
    let mut rows = Vec::with_capacity(size * size);
    for generator in &radical {
        let mut conditions = vec![Vec::with_capacity(size); size];
        for j in 0..size {
            let image = order.multiply_coordinates(generator, &order.basis_coordinates(j))?;
            let coordinates = apply(k, &inverse.columns, &image)?;
            for (row, entry) in conditions.iter_mut().zip(coordinates) {
                row.push(polynomial::divide_exact(k, &entry, &inverse.determinant)?);
            }
        }
        rows.extend(conditions);
    }
    // For q in J, J times the rows of J⁻¹ q gives the rows of q · 1.
    let (preimage, determinant) = lattice::polynomial_preimage(k, &rows, size, modulus)?;
    let entries = preimage.into_iter().flatten().collect();
    let (entries, denominator) = lowest_terms(k, entries, determinant)?;
    if denominator.is_constant() {
        return Ok(None);
    }
    Ok(Some(Basis {
        columns: entries.chunks(size).map(<[_]>::to_vec).collect(),
        denominator,
    }))
}

/// `matrix · v`, the matrix by its columns.
pub(crate) fn apply<K: Field>(
    k: &K,
    columns: &[Coordinates<K::Element>],
    v: &[Polynomial<K::Element>],
) -> Result<Coordinates<K::Element>> {
    let mut result = vec![Polynomial::zero(); v.len()];
    for (column, factor) in columns.iter().zip(v) {
        if factor.is_zero() {
            continue;
        }
        for (slot, entry) in result.iter_mut().zip(column) {
            let term = polynomial::multiply(k, entry, factor)?;
            *slot = polynomial::add(k, slot, &term)?;
        }
    }
    Ok(result)
}

/// A basis given in the coordinates of `outer`, in those of `outer`'s own
/// coordinates.
fn composed<K: Field>(
    k: &K,
    outer: &Basis<K::Element>,
    inner: &Basis<K::Element>,
) -> Result<Basis<K::Element>> {
    let mut columns = Vec::with_capacity(inner.columns.len());
    for column in &inner.columns {
        columns.push(apply(k, &outer.columns, column)?);
    }
    Ok(Basis {
        columns,
        denominator: polynomial::multiply(k, &outer.denominator, &inner.denominator)?,
    })
}

/// The same ring or a larger one in another basis, which starts with 1.
pub(crate) fn rebased<K: Field>(
    order: &FunctionField<K>,
    basis: &Basis<K::Element>,
    infinity_degrees: Vec<i64>,
) -> Result<FunctionField<K>> {
    let k = order.constants();
    let inverse = linear::inverse(k, &linear::transpose(&basis.columns))?
        .ok_or(Error::Internal("a basis is linearly dependent"))?;
    // u v / d² = Σ cⱼ (basis)ⱼ / d has c = (matrix)⁻¹ u v / d.
    let divisor = polynomial::multiply(k, &inverse.determinant, &basis.denominator)?;
    let mut products = Vec::with_capacity(order.degree());
    for u in &basis.columns {
        let mut row = Vec::with_capacity(order.degree());
        for v in &basis.columns {
            let product = order.multiply_coordinates(u, v)?;
            let mut coordinates = Vec::with_capacity(order.degree());
            for entry in apply(k, &inverse.columns, &product)? {
                coordinates.push(polynomial::divide_exact(k, &entry, &divisor)?);
            }
            row.push(coordinates);
        }
        products.push(row);
    }
    FunctionField::new(k.clone(), products, infinity_degrees)
}
