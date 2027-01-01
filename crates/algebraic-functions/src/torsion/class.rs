//! Arithmetic in the Jacobian variety with representatives of bounded
//! degree (Hess 2002, section 8, in the form that needs only ideals of `O`).
//!
//! A class of degree 0 is given by an ideal `I` of `O` of degree `n h` and
//! stands for `div(I) − h (x)_∞`, where `(x)_∞`, the divisor of poles of
//! `x`, has degree `n`. The basic operation is `(A, B) ↦ −(A + B)`. Its
//! result has an ideal of degree at most `2 g − 2 + 2 n` whatever `A` and
//! `B` are, so a multiple of a class costs the same however large it is.

use crate::error::{Error, Result};
use crate::field::Field;
use crate::function_field::FunctionField;
use crate::ideal::Ideal;
use crate::lattice::{self, Coordinates};
use crate::linear;
use crate::polynomial::{self, Polynomial};

use super::DivisorPair;

/// `div(ideal) − height · (x)_∞`, of degree 0.
#[derive(Clone, Debug)]
pub struct Class<E> {
    ideal: Ideal<E>,
    height: i64,
}

impl<E: Clone + PartialEq + std::fmt::Debug> Class<E> {
    pub fn ideal(&self) -> &Ideal<E> {
        &self.ideal
    }
}

impl<K: Field> FunctionField<K> {
    /// The class zero.
    pub fn zero_class(&self) -> Class<K::Element> {
        Class {
            ideal: self.unit_ideal(),
            height: 0,
        }
    }

    /// The class of `zeros − poles`, both ideals of `O` of the same degree.
    pub fn class_of(&self, divisor: &DivisorPair<K::Element>) -> Result<Class<K::Element>> {
        let (rest, height) = self.complement(&divisor.poles)?;
        Ok(Class {
            ideal: self.multiply_ideals(&divisor.zeros, &rest)?,
            height,
        })
    }

    /// `−(a + b)`.
    pub fn negated_sum(
        &self,
        a: &Class<K::Element>,
        b: &Class<K::Element>,
    ) -> Result<Class<K::Element>> {
        let product = self.multiply_ideals(&a.ideal, &b.ideal)?;
        if product.degree() == 0 {
            return Ok(self.zero_class());
        }
        let (ideal, height) = self.complement(&product)?;
        Ok(Class {
            ideal,
            height: height - a.height - b.height,
        })
    }

    /// `multiple · a`.
    pub fn multiple_of_class(
        &self,
        a: &Class<K::Element>,
        multiple: i64,
    ) -> Result<Class<K::Element>> {
        self.constants().run().check()?;
        match multiple {
            0 => Ok(self.zero_class()),
            1 => Ok(a.clone()),
            _ if multiple % 2 == 0 => {
                let half = self.multiple_of_class(a, -(multiple / 2))?;
                self.negated_sum(&half, &half)
            }
            _ => {
                // −(m + 1) a and then −(−(m + 1) a + a) = m a. The half is
                // nearer to zero than m, except for 1, which is above.
                let half = self.multiple_of_class(a, (multiple + 1) / 2)?;
                let even = self.negated_sum(&half, &half)?;
                self.negated_sum(&even, a)
            }
        }
    }

    /// Whether the class is zero: the ideal has a function with poles of
    /// order at most the height at infinity. Its divisor is then equal to
    /// the representative, as both have degree 0.
    pub fn is_zero_class(&self, a: &Class<K::Element>) -> Result<bool> {
        Ok(self
            .reduced_basis(&a.ideal)?
            .iter()
            .any(|u| u.degree_at_infinity <= a.height))
    }

    /// An ideal `J` of `O` and a number `k` with
    /// `div(I) + div(J) = k (x)_∞ + (u)` for a function `u`, for an ideal
    /// `I` of `O`.
    ///
    /// In a basis `u₁, …, uₙ` of `I` reduced at infinity with the degrees
    /// `dⱼ`, let `k = max dⱼ`. The leading coefficients of the `uⱼ` with
    /// respect to the normal basis form an invertible matrix, so some
    /// `u = Σ cⱼ x^(k − dⱼ) uⱼ` with constants `cⱼ` is `x^k` plus terms of
    /// lower degree. It has poles of order exactly `k` (times the
    /// ramification index) at all places over infinity, and `J = u I⁻¹`.
    ///
    /// `k` is at most `(deg I + 2 g − 2)/n + 2`, as `I` is nonspecial in
    /// degrees above `(deg I + 2 g − 2)/n`.
    fn complement(&self, ideal: &Ideal<K::Element>) -> Result<(Ideal<K::Element>, i64)> {
        let k = self.constants();
        if !ideal.denominator.is_constant() {
            return Err(Error::Internal("the complement of a fractional ideal"));
        }
        let size = self.degree();
        let basis = lattice::reduce_at_infinity(k, ideal.columns.clone(), self.infinity_degrees())?;
        let height = basis
            .iter()
            .map(|u| u.degree)
            .max()
            .ok_or(Error::Internal("an ideal has an empty basis"))?;
        // The constants cⱼ from `Σ cⱼ lead(uⱼ) = lead(1)`.
        let mut rows = Vec::with_capacity(size);
        for (row, shift) in self.infinity_degrees().iter().enumerate() {
            let mut entries = Vec::with_capacity(size);
            for u in &basis {
                let lead = match usize::try_from(u.degree - shift) {
                    Ok(power) => u.column[row].coefficient(k, power),
                    Err(_) => k.zero(),
                };
                entries.push(Polynomial::constant(k, lead));
            }
            rows.push(entries);
        }
        let mut right = vec![Polynomial::zero(); size];
        right[0] = Polynomial::one(k);
        let found = linear::solve(k, &rows, &right)?
            .ok_or(Error::Internal("a basis is not reduced at infinity"))?;
        // The common factor `determinant` is a constant and changes nothing.
        let mut function: Coordinates<K::Element> = self.zero_coordinates();
        for (u, factor) in basis.iter().zip(&found.solution) {
            if factor.is_zero() {
                continue;
            }
            let shift = usize::try_from(height - u.degree)
                .map_err(|_| Error::Internal("degrees are out of order"))?;
            let factor = Polynomial::monomial(k, factor.leading_coefficient(k), shift);
            for (slot, entry) in function.iter_mut().zip(&u.column) {
                let term = polynomial::multiply(k, entry, &factor)?;
                *slot = polynomial::add(k, slot, &term)?;
            }
        }
        // J = u I⁻¹ contains its norm N(u)/N(I).
        let norm = linear::determinant(k, &self.multiplication_rows(&function)?)?;
        let mut of_ideal = Polynomial::one(k);
        for (index, column) in ideal.columns.iter().enumerate() {
            of_ideal = polynomial::multiply(k, &of_ideal, &column[index])?;
        }
        let modulus = polynomial::divide_exact(k, &norm, &of_ideal)?;
        let inverse = self.invert_ideal(ideal)?;
        let mut columns = Vec::with_capacity(size);
        for column in &inverse.columns {
            let product = self.multiply_coordinates(&function, column)?;
            let mut entries = Vec::with_capacity(size);
            for entry in &product {
                entries.push(polynomial::divide_exact(k, entry, &inverse.denominator)?);
            }
            columns.push(entries);
        }
        Ok((
            Ideal {
                columns: lattice::hermite_form_modulo(k, &columns, size, &modulus)?,
                denominator: Polynomial::one(k),
            },
            height,
        ))
    }
}
