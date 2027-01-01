//! Linear forms with rational coefficients.

use verin_arithmetic::Rational;
use verin_execution::{Interrupt, Run};

use crate::polynomial::Polynomial;

/// `Σ coefficients[i] x_i + constant`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LinearForm {
    pub(crate) coefficients: Vec<Rational>,
    pub(crate) constant: Rational,
}

impl LinearForm {
    pub(crate) fn zero(count: usize) -> LinearForm {
        LinearForm {
            coefficients: vec![Rational::ZERO; count],
            constant: Rational::ZERO,
        }
    }

    /// `None` when the total degree is above one.
    pub(crate) fn read(p: &Polynomial) -> Option<LinearForm> {
        let mut form = LinearForm::zero(p.variable_count());
        for (monomial, coefficient) in p.terms() {
            let value = Rational::from_integer(coefficient.clone());
            match monomial.total_degree() {
                0 => form.constant = value,
                1 => {
                    let index = monomial.exponents().iter().position(|&e| e == 1)?;
                    form.coefficients[index] = value;
                }
                _ => return None,
            }
        }
        Some(form)
    }

    /// The coefficients of the variables, in order.
    pub fn coefficients(&self) -> &[Rational] {
        &self.coefficients
    }

    pub fn constant(&self) -> &Rational {
        &self.constant
    }

    pub(crate) fn is_constant(&self) -> bool {
        self.coefficients.iter().all(Rational::is_zero)
    }

    /// `self + factor * other`.
    pub(crate) fn add_scaled(
        &self,
        factor: &Rational,
        other: &LinearForm,
        run: &Run,
    ) -> Result<LinearForm, Interrupt> {
        let mut coefficients = Vec::with_capacity(self.coefficients.len());
        for (a, b) in self.coefficients.iter().zip(&other.coefficients) {
            coefficients.push(a.add(&b.multiply(factor, run)?, run)?);
        }
        Ok(LinearForm {
            coefficients,
            constant: self
                .constant
                .add(&other.constant.multiply(factor, run)?, run)?,
        })
    }

    pub(crate) fn scale(&self, factor: &Rational, run: &Run) -> Result<LinearForm, Interrupt> {
        LinearForm::zero(self.coefficients.len()).add_scaled(factor, self, run)
    }

    pub(crate) fn negate(&self) -> LinearForm {
        LinearForm {
            coefficients: self.coefficients.iter().map(Rational::negate).collect(),
            constant: self.constant.negate(),
        }
    }

    pub(crate) fn evaluate(&self, point: &[Rational], run: &Run) -> Result<Rational, Interrupt> {
        let mut value = self.constant.clone();
        for (coefficient, coordinate) in self.coefficients.iter().zip(point) {
            if !coefficient.is_zero() {
                value = value.add(&coefficient.multiply(coordinate, run)?, run)?;
            }
        }
        Ok(value)
    }
}
