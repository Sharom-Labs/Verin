//! Riemann–Roch spaces (Hess 2002): for a divisor `D` with finite places
//! and an integer `m`, the functions `u` with `ord_P(u) ≥ ord_P(D)` at the
//! finite places and poles of order at most `m` (times the ramification
//! index) at infinity. That is `L(m (x)_∞ − D)`.
//!
//! In a `K[x]`-basis `u₁, …, uₙ` of the ideal of `D` that is reduced at
//! infinity, the degree of `Σ pⱼ uⱼ` is `max (deg pⱼ + deg uⱼ)`, so the
//! `x^i uⱼ` with `i + deg uⱼ ≤ m` are a basis of the space.

use crate::error::Result;
use crate::field::Field;
use crate::function_field::{Element, FunctionField};
use crate::ideal::Ideal;
use crate::lattice::{self, Coordinates};

/// A basis element of an ideal and its degree at infinity.
pub struct Generator<E> {
    pub degree_at_infinity: i64,
    numerators: Coordinates<E>,
}

impl<K: Field> FunctionField<K> {
    /// A basis of the ideal over `K[x]` that is reduced at infinity.
    pub fn reduced_basis(&self, ideal: &Ideal<K::Element>) -> Result<Vec<Generator<K::Element>>> {
        let below = ideal.denominator.degree_or_zero() as i64;
        let reduced = lattice::reduce_at_infinity(
            self.constants(),
            ideal.columns.clone(),
            self.infinity_degrees(),
        )?;
        Ok(reduced
            .into_iter()
            .map(|found| Generator {
                degree_at_infinity: found.degree - below,
                numerators: found.column,
            })
            .collect())
    }

    /// The dimension over `K` of the functions of the ideal with degree at
    /// most `degree` at infinity.
    pub fn dimension(&self, ideal: &Ideal<K::Element>, degree: i64) -> Result<i64> {
        let basis = self.reduced_basis(ideal)?;
        Ok(basis
            .iter()
            .map(|u| (degree - u.degree_at_infinity + 1).max(0))
            .sum())
    }

    /// A nonzero function of the ideal without poles at infinity, if there
    /// is one.
    ///
    /// For an ideal whose divisor `D` has degree 0 this decides whether `D`
    /// is principal: such a function `u` has `(u) ≥ D`, and both have
    /// degree 0, so `(u) = D`; and a generator with `(u) = D` is such a
    /// function.
    pub fn function_regular_at_infinity(
        &self,
        ideal: &Ideal<K::Element>,
    ) -> Result<Option<Element<K::Element>>> {
        for found in self.reduced_basis(ideal)? {
            if found.degree_at_infinity <= 0 {
                return self
                    .element(found.numerators, ideal.denominator.clone())
                    .map(Some);
            }
        }
        Ok(None)
    }
}
