//! Boundary between the reference reader and the extracted pair arithmetic.
//! The reader supplies one atom table for all operands, including the guards.
use verin_arithmetic::{ArithmeticError, Rational};
use verin_execution::Run;
use verin_kernel::{Ctx, Error};
use verin_polynomials::{
    Monomial, MonomialOrder::Lexicographic, MultivariateRationalPolynomial as Q, PolynomialError,
};

use super::Polynomial;
use crate::core::{
    algebra::CertificateAlgebra, gaussian::Gaussian, identity::GaussianPolynomial as Pair,
    reading::ReadingAlgebra,
};

fn pair(ctx: &Ctx<'_>, width: usize, p: &Polynomial) -> Result<Pair, PolynomialError> {
    let mut re = Vec::new();
    let mut im = Vec::new();
    for (powers, g) in p.terms() {
        if !g.real.is_zero() {
            re.push((Monomial::from_slice(powers), g.real.clone()));
        }
        if !g.imaginary.is_zero() {
            im.push((Monomial::from_slice(powers), g.imaginary.clone()));
        }
    }
    Ok(Pair {
        real: Q::new(width, Lexicographic, re, ctx.run())?,
        imaginary: Q::new(width, Lexicographic, im, ctx.run())?,
    })
}

/// Use one ring for both coordinates and every polynomial in a certificate.
/// Packing and equality of canonical sparse storage are adapter obligations;
/// sum, product, and positive powers use the proved Stage 3a operations.
pub(super) struct CertificatePolynomials(pub usize);

impl CertificatePolynomials {
    pub(super) fn pack(&self, ctx: &Ctx<'_>, p: &Polynomial) -> Result<Option<Pair>, Error> {
        match pair(ctx, self.0, p) {
            Ok(p) => Ok(Some(p)),
            Err(PolynomialError::Interrupted(i)) => Err(i.into()),
            Err(_) => Ok(None),
        }
    }
}

fn arithmetic_error(error: PolynomialError) -> ArithmeticError {
    match error {
        PolynomialError::Interrupted(i) => i.into(),
        _ => ArithmeticError::NotDetermined,
    }
}

fn bounded(result: Result<Pair, PolynomialError>) -> Result<Option<Pair>, ArithmeticError> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(PolynomialError::Interrupted(i)) => Err(i.into()),
        Err(_) => Ok(None),
    }
}

impl ReadingAlgebra<Pair> for CertificatePolynomials {
    fn constant(&self, value: Gaussian) -> Pair {
        Pair {
            real: Q::constant(self.0, Lexicographic, value.real),
            imaginary: Q::constant(self.0, Lexicographic, value.imaginary),
        }
    }

    fn variable(&self, index: usize) -> Option<Pair> {
        Some(Pair {
            real: Q::variable(self.0, Lexicographic, index)?,
            imaginary: Q::zero(self.0, Lexicographic),
        })
    }

    fn zero_polynomial(&self, value: &Pair) -> bool {
        value.is_zero()
    }

    fn one_polynomial(&self, value: &Pair) -> bool {
        value.imaginary.is_zero()
            && matches!(value.real.terms(), [(m, r)] if m.total_degree() == 0 && r == &Rational::ONE)
    }

    fn sum(&self, a: &Pair, b: &Pair, run: &Run) -> Result<Pair, ArithmeticError> {
        a.add(b, run).map_err(arithmetic_error)
    }

    fn product(&self, a: &Pair, b: &Pair, run: &Run) -> Result<Option<Pair>, ArithmeticError> {
        bounded(a.multiply(b, run))
    }

    fn natural_power(&self, a: &Pair, n: u64, run: &Run) -> Result<Option<Pair>, ArithmeticError> {
        if n == 0 {
            Ok(Some(self.constant(Gaussian::ONE)))
        } else {
            bounded(a.positive_power(n, run))
        }
    }
}

impl CertificateAlgebra<Pair> for CertificatePolynomials {
    fn equal(&self, a: &Pair, b: &Pair) -> bool {
        a.real == b.real && a.imaginary == b.imaginary
    }
}
