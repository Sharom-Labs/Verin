//! Boundary between the reference reader and the extracted pair arithmetic.
//! The reader supplies one atom table for all operands, including the guards.
use cedar_arithmetic::{ArithmeticError, Rational};
use cedar_execution::Run;
use cedar_kernel::{Ctx, Error};
use cedar_polynomials::{
    Monomial, MonomialOrder::Lexicographic, MultivariateRationalPolynomial as Q, PolynomialError,
};

use super::{Polynomial, Reading};
use crate::core::{
    algebra::CertificateAlgebra,
    gaussian::Gaussian,
    identity::{self, GaussianPolynomial as Pair, Obstruction},
    reading::ReadingAlgebra,
};

/// Size limits and failure to find a divisibility witness decline a proof.
/// Cancellation of the run must still propagate to the caller.
fn accepted(answer: Result<bool, PolynomialError>) -> Result<bool, Error> {
    match answer {
        Ok(result) => Ok(result),
        Err(PolynomialError::Interrupted(i)) => Err(i.into()),
        Err(_) => Ok(false),
    }
}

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

pub(super) fn crosses(
    ctx: &Ctx<'_>,
    width: usize,
    left: &Reading,
    right: &Reading,
) -> Result<bool, Error> {
    let p = |a| pair(ctx, width, a);
    accepted((|| {
        identity::cross_products(
            &p(&left.numerator)?,
            &p(&left.denominator)?,
            &p(&right.numerator)?,
            &p(&right.denominator)?,
            ctx.run(),
        )
    })())
}

/// Append an obstruction, rejecting the everywhere-false condition before
/// removing nonzero constants. The maximum degree is only a witness hint.
pub(super) fn push(out: &mut Vec<Obstruction>, p: Pair) -> bool {
    let Some(exponent) = p.real.total_degree().max(p.imaginary.total_degree()) else {
        return false;
    };
    if exponent != 0 {
        out.push(Obstruction {
            polynomial: p,
            exponent,
        });
    }
    true
}

pub(super) fn restrictions(
    ctx: &Ctx<'_>,
    width: usize,
    values: &[Polynomial],
    out: &mut Vec<Obstruction>,
) -> Result<bool, Error> {
    for value in values {
        if value.is_zero() {
            return Ok(false);
        }
        if !value.is_constant() && !accepted(pair(ctx, width, value).map(|p| push(out, p)))? {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(super) fn difference(
    ctx: &Ctx<'_>,
    width: usize,
    a: &Reading,
    b: &Reading,
    out: &mut Vec<Obstruction>,
) -> Result<bool, Error> {
    let p = |v| pair(ctx, width, v);
    accepted(
        (|| {
            identity::cross_difference(
                &p(&a.numerator)?,
                &p(&a.denominator)?,
                &p(&b.numerator)?,
                &p(&b.denominator)?,
                ctx.run(),
            )
        })()
        .map(|v| push(out, v)),
    )
}

pub(super) fn domains(ctx: &Ctx<'_>, l: &[Obstruction], r: &[Obstruction]) -> Result<bool, Error> {
    Ok(accepted(identity::vanish_together(l, r, ctx.run()))?
        && accepted(identity::vanish_together(r, l, ctx.run()))?)
}
