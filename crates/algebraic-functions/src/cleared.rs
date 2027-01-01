//! The algebra of an integrand without fractions.

use crate::algebra::{Algebra, over_common_denominator};
use crate::error::Result;
use crate::field::{AlgebraicExtension, Field};
use crate::fraction::Fraction;
use crate::polynomial::{self, Polynomial};

/// The algebra of the integrand without fractions: elements are vectors of
/// polynomials, and the two denominators are kept apart. Lowest terms
/// would cost far more than the products.
pub(crate) struct Cleared<E> {
    /// `product_denominator` times the products of the monomials.
    products: Vec<Vec<Vec<Polynomial<E>>>>,
    product_denominator: Polynomial<E>,
    /// `derivative_denominator` times the derivatives of the monomials.
    derivatives: Vec<Vec<Polynomial<E>>>,
    derivative_denominator: Polynomial<E>,
}

impl<E: Clone + PartialEq + std::fmt::Debug> Cleared<E> {
    pub(crate) fn new<K: Field<Element = E>>(k: &K, algebra: &Algebra<E>) -> Result<Self> {
        let size = algebra.dimension();
        let products: Vec<Fraction<E>> = algebra
            .products()
            .iter()
            .flatten()
            .flatten()
            .cloned()
            .collect();
        let derivatives: Vec<Fraction<E>> =
            algebra.derivatives().iter().flatten().cloned().collect();
        let (products, product_denominator) = over_common_denominator(k, &products)?;
        let (derivatives, derivative_denominator) = over_common_denominator(k, &derivatives)?;
        let rows = |entries: &[Polynomial<E>]| -> Vec<Vec<Polynomial<E>>> {
            entries.chunks(size).map(<[_]>::to_vec).collect()
        };
        Ok(Cleared {
            products: products.chunks(size * size).map(rows).collect(),
            product_denominator,
            derivatives: rows(&derivatives),
            derivative_denominator,
        })
    }

    /// The same algebra over an extension of the constants.
    pub(crate) fn embedded<K: Field<Element = E>>(
        &self,
        constants: &AlgebraicExtension<K>,
    ) -> Cleared<Polynomial<E>> {
        let rows = |rows: &Vec<Vec<Polynomial<E>>>| {
            let row = |row: &Vec<Polynomial<E>>| {
                row.iter().map(|p| constants.embed_polynomial(p)).collect()
            };
            rows.iter().map(row).collect()
        };
        Cleared {
            products: self.products.iter().map(rows).collect(),
            product_denominator: constants.embed_polynomial(&self.product_denominator),
            derivatives: rows(&self.derivatives),
            derivative_denominator: constants.embed_polynomial(&self.derivative_denominator),
        }
    }

    pub(crate) fn derivative_denominator(&self) -> &Polynomial<E> {
        &self.derivative_denominator
    }

    pub(crate) fn dimension(&self) -> usize {
        self.derivatives.len()
    }

    pub(crate) fn product_denominator(&self) -> &Polynomial<E> {
        &self.product_denominator
    }

    /// `product_denominator · a · b`.
    pub(crate) fn multiply<L: Field<Element = E>>(
        &self,
        k: &L,
        a: &[Polynomial<E>],
        b: &[Polynomial<E>],
    ) -> Result<Vec<Polynomial<E>>> {
        let mut result = vec![Polynomial::zero(); self.dimension()];
        for (x, row) in a.iter().zip(&self.products) {
            for (y, product) in b.iter().zip(row) {
                if x.is_zero() || y.is_zero() {
                    continue;
                }
                let coefficient = polynomial::multiply(k, x, y)?;
                add_multiple(k, &mut result, &coefficient, product)?;
            }
        }
        Ok(result)
    }

    /// `derivative_denominator · a′`.
    pub(crate) fn derivative<L: Field<Element = E>>(
        &self,
        k: &L,
        a: &[Polynomial<E>],
    ) -> Result<Vec<Polynomial<E>>> {
        let mut result = Vec::with_capacity(a.len());
        for entry in a {
            let own = polynomial::derivative(k, entry)?;
            result.push(polynomial::multiply(k, &own, &self.derivative_denominator)?);
        }
        for (entry, of_monomial) in a.iter().zip(&self.derivatives) {
            add_multiple(k, &mut result, entry, of_monomial)?;
        }
        Ok(result)
    }
}

/// Adds `factor · values` to `sum`.
fn add_multiple<K: Field>(
    k: &K,
    sum: &mut [Polynomial<K::Element>],
    factor: &Polynomial<K::Element>,
    values: &[Polynomial<K::Element>],
) -> Result<()> {
    for (slot, value) in sum.iter_mut().zip(values) {
        if !value.is_zero() {
            *slot = polynomial::add(k, slot, &polynomial::multiply(k, factor, value)?)?;
        }
    }
    Ok(())
}
