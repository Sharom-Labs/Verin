//! Sparse multivariate polynomials over the Gaussian integers `Z[i]`,
//! stored as two integer polynomials: `real + i * imaginary`.
//!
//! Only what the gcd needs: exact division reduces to integer exact
//! division through the norm, `p / h = p * conj(h) / (h * conj(h))` with
//! `h * conj(h) = real(h)^2 + imaginary(h)^2` an integer polynomial, which
//! divides both parts of `p * conj(h)` exactly exactly when `h` divides `p`.

mod gcd;
mod integer;

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::exact_division::divide_exactly;
use super::variables::{divide_coefficients, scale};
use super::{Monomial, MonomialOrder, MultivariateIntegerPolynomial};
use crate::PolynomialError;
pub(crate) use integer::GaussianInteger;

type Polynomial = MultivariateIntegerPolynomial;

/// A polynomial `real + i * imaginary` with integer polynomials `real` and
/// `imaginary` in the same ring. The form is unique, so derived equality
/// is value equality.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct MultivariateGaussianPolynomial {
    real: Polynomial,
    imaginary: Polynomial,
}

impl MultivariateGaussianPolynomial {
    /// `real + i * imaginary`; both in one ring (variables and order).
    pub fn new(
        real: Polynomial,
        imaginary: Polynomial,
    ) -> Result<MultivariateGaussianPolynomial, PolynomialError> {
        if real.variable_count() != imaginary.variable_count() || real.order() != imaginary.order()
        {
            return Err(PolynomialError::DifferentRings);
        }
        Ok(MultivariateGaussianPolynomial { real, imaginary })
    }

    pub fn real(&self) -> &Polynomial {
        &self.real
    }

    pub fn imaginary(&self) -> &Polynomial {
        &self.imaginary
    }

    pub fn variable_count(&self) -> usize {
        self.real.variable_count()
    }

    pub fn order(&self) -> MonomialOrder {
        self.real.order()
    }

    pub fn is_zero(&self) -> bool {
        self.real.is_zero() && self.imaginary.is_zero()
    }

    pub fn zero(variable_count: usize, order: MonomialOrder) -> MultivariateGaussianPolynomial {
        let zero = Polynomial::zero(variable_count, order);
        MultivariateGaussianPolynomial {
            real: zero.clone(),
            imaginary: zero,
        }
    }

    pub fn multiply(
        &self,
        other: &MultivariateGaussianPolynomial,
        run: &Run,
    ) -> Result<MultivariateGaussianPolynomial, PolynomialError> {
        let rr = self.real.multiply(&other.real, run)?;
        let ii = self.imaginary.multiply(&other.imaginary, run)?;
        let ri = self.real.multiply(&other.imaginary, run)?;
        let ir = self.imaginary.multiply(&other.real, run)?;
        MultivariateGaussianPolynomial::new(rr.subtract(&ii)?, ri.add(&ir)?)
    }

    fn subtract(&self, other: &Self) -> Result<Self, PolynomialError> {
        Self::new(
            self.real.subtract(&other.real)?,
            self.imaginary.subtract(&other.imaginary)?,
        )
    }

    fn term_count(&self) -> usize {
        self.real
            .terms()
            .len()
            .saturating_add(self.imaginary.terms().len())
    }

    /// Exact division by a monic linear polynomial in one of the variables.
    fn linear_quotient(&self, divisor: &Self, run: &Run) -> Result<Option<Self>, PolynomialError> {
        use super::linear_division as blocks;
        let Some(x) = blocks::variable(&divisor.real, Some(&divisor.imaginary), 1) else {
            return Ok(None);
        };
        self.linear_quotient_in(divisor, x, run)
    }

    fn linear_quotient_in(
        &self,
        divisor: &Self,
        x: usize,
        run: &Run,
    ) -> Result<Option<Self>, PolynomialError> {
        use super::linear_division as blocks;
        let (Some(real), Some(imaginary)) = (
            blocks::coefficients(&self.real, x),
            blocks::coefficients(&self.imaginary, x),
        ) else {
            return Ok(None);
        };
        let tail = Self::new(blocks::tail(&divisor.real, x), divisor.imaginary.clone())?;
        let mut carry = Self::zero(self.variable_count(), self.order());
        let mut real_result = Vec::new();
        let mut imaginary_result = Vec::new();
        for (r, i) in real.into_iter().zip(imaginary).rev() {
            carry = Self::new(r, i)?.subtract(&tail.multiply(&carry, run)?)?;
            real_result.push(carry.real.clone());
            imaginary_result.push(carry.imaginary.clone());
        }
        real_result.pop();
        imaginary_result.pop();
        if !carry.is_zero() {
            return Ok(None);
        }
        Ok(Some(Self::new(
            blocks::assemble(&self.real, x, real_result)?,
            blocks::assemble(&self.imaginary, x, imaginary_result)?,
        )?))
    }

    /// `self / divisor` when `divisor` (nonzero) divides exactly, `None`
    /// otherwise.
    pub fn divide_exact(
        &self,
        divisor: &MultivariateGaussianPolynomial,
        run: &Run,
    ) -> Result<Option<MultivariateGaussianPolynomial>, PolynomialError> {
        if divisor.is_zero() {
            return Err(PolynomialError::DivisionByZero);
        }
        if divisor.imaginary.is_zero() {
            let real = exact_or_zero(&self.real, &divisor.real, run)?;
            let imaginary = exact_or_zero(&self.imaginary, &divisor.real, run)?;
            return Ok(match (real, imaginary) {
                (Some(real), Some(imaginary)) => Some(Self::new(real, imaginary)?),
                _ => None,
            });
        }
        if self.term_count() >= super::linear_division::MIN_TERMS
            && self.variable_count() == divisor.variable_count()
            && self.order() == divisor.order()
            && let Some(quotient) = match self.linear_quotient(divisor, run) {
                Err(PolynomialError::ExponentOverflow) => None,
                result => result?,
            }
        {
            return Ok(Some(quotient));
        }
        let norm = divisor
            .real
            .multiply(&divisor.real, run)?
            .add(&divisor.imaginary.multiply(&divisor.imaginary, run)?)?;
        // p * conj(h) = (pr hr + pi hi) + i (pi hr - pr hi).
        let real = self
            .real
            .multiply(&divisor.real, run)?
            .add(&self.imaginary.multiply(&divisor.imaginary, run)?)?;
        let imaginary = self
            .imaginary
            .multiply(&divisor.real, run)?
            .subtract(&self.real.multiply(&divisor.imaginary, run)?)?;
        let real = exact_or_zero(&real, &norm, run)?;
        let imaginary = exact_or_zero(&imaginary, &norm, run)?;
        Ok(match (real, imaginary) {
            (Some(real), Some(imaginary)) => Some(Self::new(real, imaginary)?),
            _ => None,
        })
    }

    /// The coefficient of `monomial`.
    pub(crate) fn coefficient(&self, monomial: &Monomial) -> GaussianInteger {
        let find = |polynomial: &Polynomial| {
            polynomial
                .terms()
                .iter()
                .find(|(candidate, _)| candidate == monomial)
                .map_or(Integer::ZERO, |(_, value)| value.clone())
        };
        GaussianInteger::new(find(&self.real), find(&self.imaginary))
    }

    /// The largest monomial of either part in the polynomials' order.
    pub(crate) fn leading_monomial(&self) -> Option<Monomial> {
        let order = self.order();
        match (self.real.leading_term(), self.imaginary.leading_term()) {
            (None, None) => None,
            (Some((m, _)), None) | (None, Some((m, _))) => Some(m.clone()),
            (Some((a, _)), Some((b, _))) => Some(if a.compare(b, order).is_ge() {
                a.clone()
            } else {
                b.clone()
            }),
        }
    }

    pub(crate) fn leading_coefficient(&self) -> GaussianInteger {
        match self.leading_monomial() {
            Some(monomial) => self.coefficient(&monomial),
            None => GaussianInteger::zero(),
        }
    }

    /// The gcd of the coefficients, normalized; zero for zero.
    pub(crate) fn content(&self, run: &Run) -> Result<GaussianInteger, PolynomialError> {
        let mut content = GaussianInteger::zero();
        for polynomial in [&self.real, &self.imaginary] {
            for (monomial, _) in polynomial.terms() {
                content = content.gcd(&self.coefficient(monomial), run)?;
                if content.is_unit(run)? {
                    return Ok(content);
                }
            }
        }
        Ok(content)
    }

    /// `self * c`.
    pub(crate) fn scale(
        &self,
        c: &GaussianInteger,
        run: &Run,
    ) -> Result<MultivariateGaussianPolynomial, PolynomialError> {
        let rr = scale_or_zero(&self.real, &c.real, run)?;
        let ii = scale_or_zero(&self.imaginary, &c.imaginary, run)?;
        let ri = scale_or_zero(&self.real, &c.imaginary, run)?;
        let ir = scale_or_zero(&self.imaginary, &c.real, run)?;
        Self::new(rr.subtract(&ii)?, ri.add(&ir)?)
    }

    /// `self / c` for a constant `c` dividing every coefficient.
    pub(crate) fn divide_constant(
        &self,
        c: &GaussianInteger,
        run: &Run,
    ) -> Result<MultivariateGaussianPolynomial, PolynomialError> {
        let product = self.scale(&c.conjugate(), run)?;
        let norm = c.norm(run)?;
        Self::new(
            divide_coefficients(&product.real, &norm, run)?,
            divide_coefficients(&product.imaginary, &norm, run)?,
        )
    }

    /// The unit associate with positive real and nonnegative imaginary part
    /// in its leading coefficient; zero stays zero.
    pub fn normalized(&self) -> MultivariateGaussianPolynomial {
        self.rotate(self.leading_coefficient().normalizing_power())
    }

    /// `self * i^k`.
    pub(crate) fn rotate(&self, k: u32) -> MultivariateGaussianPolynomial {
        let mut value = self.clone();
        let mut step = 0;
        while step < k % 4 {
            value = MultivariateGaussianPolynomial {
                real: value.imaginary.negate(),
                imaginary: value.real,
            };
            step += 1;
        }
        value
    }
}

fn scale_or_zero(
    polynomial: &Polynomial,
    factor: &Integer,
    run: &Run,
) -> Result<Polynomial, PolynomialError> {
    if factor.is_zero() {
        return Ok(Polynomial::zero(
            polynomial.variable_count(),
            polynomial.order(),
        ));
    }
    scale(polynomial, factor, run)
}

fn exact_or_zero(
    dividend: &Polynomial,
    divisor: &Polynomial,
    run: &Run,
) -> Result<Option<Polynomial>, PolynomialError> {
    if dividend.is_zero() {
        return Ok(Some(dividend.clone()));
    }
    divide_exactly(dividend, divisor, run)
}
