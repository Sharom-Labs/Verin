//! Identity checks after polynomial reading. Coordinates in a pair belong to
//! the same rational polynomial ring, including the order and atom numbering.
//! A failed test or a size refusal is not evidence of inequality.

use verin_arithmetic::Rational;
use verin_execution::Run;
use verin_polynomials::{Monomial, MultivariateRationalPolynomial as Q, PolynomialError};

type Checked<T> = Result<T, PolynomialError>;

#[derive(Clone)]
pub struct GaussianPolynomial {
    pub real: Q,
    pub imaginary: Q,
}

/// `exponent` is only a search hint. Any positive exponent witnessing
/// divisibility suffices; the proof does not trust a degree calculation.
pub struct Obstruction {
    pub polynomial: GaussianPolynomial,
    pub exponent: u64,
}

fn budget(a: &Q, b: &Q) -> Checked<()> {
    let m = a.term_count();
    let n = b.term_count();
    if m > 20000 || n > 20000 || m * n > 160000 {
        return Err(PolynomialError::Undecided);
    }
    Ok(())
}

fn times(a: &Q, b: &Q, run: &Run) -> Checked<Q> {
    budget(a, b)?;
    let result = a.multiply_schoolbook(b, run)?;
    if result.term_count() > 20000 {
        return Err(PolynomialError::Undecided);
    }
    Ok(result)
}

impl GaussianPolynomial {
    pub fn is_zero(&self) -> bool {
        self.real.is_zero() && self.imaginary.is_zero()
    }

    pub fn add(&self, b: &Self, run: &Run) -> Checked<Self> {
        Ok(Self {
            real: self.real.add(&b.real, run)?,
            imaginary: self.imaginary.add(&b.imaginary, run)?,
        })
    }

    pub fn subtract(&self, b: &Self, run: &Run) -> Checked<Self> {
        Ok(Self {
            real: self.real.subtract(&b.real, run)?,
            imaginary: self.imaginary.subtract(&b.imaginary, run)?,
        })
    }

    /// Multiply both coordinates by the same rational term.
    pub fn scale(&self, m: &Monomial, c: &Rational, run: &Run) -> Checked<Self> {
        Ok(Self {
            real: self.real.multiply_by_term(m, c, run)?,
            imaginary: self.imaginary.multiply_by_term(m, c, run)?,
        })
    }

    pub fn multiply(&self, b: &Self, run: &Run) -> Checked<Self> {
        let ac = times(&self.real, &b.real, run)?;
        if self.imaginary.is_zero() && b.imaginary.is_zero() {
            return Ok(Self {
                real: ac,
                imaginary: self.imaginary.clone(),
            });
        }
        let bd = times(&self.imaginary, &b.imaginary, run)?;
        let ad = times(&self.real, &b.imaginary, run)?;
        let bc = times(&self.imaginary, &b.real, run)?;
        Ok(Self {
            real: ac.subtract(&bd, run)?,
            imaginary: ad.add(&bc, run)?,
        })
    }

    /// A real polynomial divides both rational coordinates separately.
    fn over_real(&self, divisor: &Q, run: &Run) -> Checked<Self> {
        if divisor.is_zero() {
            return Err(PolynomialError::DivisionByZero);
        }
        Ok(Self {
            real: self.real.divide_exact(divisor, run)?,
            imaginary: self.imaginary.divide_exact(divisor, run)?,
        })
    }

    /// Conjugate coefficients only. Conjugating the indeterminates would
    /// be wrong; the atom values are arbitrary complex numbers.
    pub fn divide_exact(&self, b: &Self, run: &Run) -> Checked<Self> {
        if b.imaginary.is_zero() {
            return self.over_real(&b.real, run);
        }
        let cc = times(&b.real, &b.real, run)?;
        let dd = times(&b.imaginary, &b.imaginary, run)?;
        let norm = cc.add(&dd, run)?;
        let ac = times(&self.real, &b.real, run)?;
        let bd = times(&self.imaginary, &b.imaginary, run)?;
        let bc = times(&self.imaginary, &b.real, run)?;
        let ad = times(&self.real, &b.imaginary, run)?;
        let top = Self {
            real: ac.add(&bd, run)?,
            imaginary: bc.subtract(&ad, run)?,
        };
        top.over_real(&norm, run)
    }

    pub fn positive_power(&self, n: u64, run: &Run) -> Checked<Self> {
        if n == 0 || n > 4096 {
            return Err(PolynomialError::Undecided);
        }
        let mut result = self.clone();
        let mut i = 1;
        while i < n {
            result = result.multiply(self, run)?;
            i += 1;
        }
        Ok(result)
    }
}

/// The numerator of a difference. Also used to lower an unshared `≠` guard.
pub fn cross_difference(
    a: &GaussianPolynomial,
    b: &GaussianPolynomial,
    c: &GaussianPolynomial,
    d: &GaussianPolynomial,
    run: &Run,
) -> Checked<GaussianPolynomial> {
    let left = a.multiply(d, run)?;
    let right = c.multiply(b, run)?;
    left.subtract(&right, run)
}

pub fn cross_products(
    a: &GaussianPolynomial,
    b: &GaussianPolynomial,
    c: &GaussianPolynomial,
    d: &GaussianPolynomial,
    run: &Run,
) -> Checked<bool> {
    if b.is_zero() || d.is_zero() {
        return Ok(false);
    }
    Ok(cross_difference(a, b, c, d, run)?.is_zero())
}

fn product(factors: &[Obstruction], run: &Run) -> Checked<GaussianPolynomial> {
    if factors.is_empty() {
        return Err(PolynomialError::Undecided);
    }
    let mut value = factors[0].polynomial.clone();
    let mut i = 1;
    while i < factors.len() {
        value = value.multiply(&factors[i].polynomial, run)?;
        i += 1;
    }
    Ok(value)
}

fn witness(p: &Obstruction, base: &GaussianPolynomial, run: &Run) -> Checked<()> {
    let power = base.positive_power(p.exponent, run)?;
    power.divide_exact(&p.polynomial, run)?;
    Ok(())
}

/// One inclusion of zero sets. Check both directions for equal domains.
/// Non-divisibility, overflow or a refused witness gives no positive answer.
pub fn vanish_together(these: &[Obstruction], those: &[Obstruction], run: &Run) -> Checked<bool> {
    if these.is_empty() {
        return Ok(true);
    }
    let base = product(those, run)?;
    let mut i = 0;
    while i < these.len() {
        witness(&these[i], &base, run)?;
        i += 1;
    }
    Ok(true)
}
