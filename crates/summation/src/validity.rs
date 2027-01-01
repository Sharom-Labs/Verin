//! For which values of the parameters a formula holds: where it is defined.
//!
//! The algorithms divide by many polynomials in the parameters, and most of
//! these divisions leave no trace in the answer. Fix the index `n`. Then
//! `Σ_{j=m}^{n-1} f(j)` and `g(n) - g(m)` are rational functions of the
//! parameters that agree where nothing vanishes, so they agree wherever
//! both are defined. So a formula needs the conditions under which its own
//! terms are defined, and no others. The same holds for the value of an
//! infinite sum, which depends analytically on the parameters where the
//! terms are defined and the formula stays so.

use verin_kernel::Error;
use verin_polynomials::MultivariateIntegerPolynomial;

use crate::difference_field::{Element, Tower};
use crate::field::{ConstantField, Field, Fraction, ParameterField};
use crate::infinite::hypergeometric::Value;
use crate::infinite::rational::PolygammaSum;
use crate::polynomial::{self, Polynomial};
use crate::polynomial_error;
use crate::reading::{Constant, Constants};
use crate::shift::distance;

/// How many of the first indices are looked at for implied conditions.
const FIRST: i64 = 8;

/// The conditions, without repeats and without those that follow from the
/// others by a shift of the index.
#[derive(Clone, Debug, Default)]
pub struct Validity {
    /// Irreducible polynomials in the parameters that are not zero.
    pub nonzero: Vec<MultivariateIntegerPolynomial>,
    /// Polynomials in the index without an integer root from the start on.
    pub without_roots: Vec<Polynomial<Constant>>,
}

/// `p = content · primitive`, where the coefficients of the primitive part
/// are polynomials in the parameters without a common factor: it does not
/// vanish identically for special values, unless all of them do.
pub fn split_content(
    k: &ParameterField<'_, '_>,
    p: &Polynomial<Constant>,
) -> Result<(Constant, Polynomial<Constant>), Error> {
    let run = k.ctx.run();
    let mut above: Option<MultivariateIntegerPolynomial> = None;
    let mut below = k.one().denominator;
    for c in p.coefficients() {
        k.check()?;
        if c.numerator.is_zero() {
            continue;
        }
        k.spend_common(&below, &c.denominator)?;
        above = Some(match above {
            Some(old) => {
                k.spend_common(&old, &c.numerator)?;
                old.gcd(&c.numerator, run).map_err(polynomial_error)?.0
            }
            None => c.numerator.clone(),
        });
        // The least common multiple of the denominators.
        let (_, _, rest) = below.gcd(&c.denominator, run).map_err(polynomial_error)?;
        below = k.product(&below, &rest)?;
    }
    let Some(above) = above else {
        return Ok((k.one(), p.clone()));
    };
    let content = k.polynomial_fraction(above, below)?;
    let primitive = polynomial::scale(k, p, &k.inverse(&content)?)?;
    Ok((content, primitive))
}

/// A fraction as `(u P)/(v Q)` with primitive `P` and `Q` and coprime `u` and
/// `v` in the parameters.
pub struct Cleared {
    pub factor: Constant,
    pub numerator: Polynomial<Constant>,
    pub denominator: Polynomial<Constant>,
}

pub fn cleared(k: &ParameterField<'_, '_>, a: &Fraction<Constant>) -> Result<Cleared, Error> {
    let (above, numerator) = split_content(k, &a.numerator)?;
    let (below, denominator) = split_content(k, &a.denominator)?;
    Ok(Cleared {
        factor: k.divide(&above, &below)?,
        numerator,
        denominator,
    })
}

impl Validity {
    /// The conditions for a polynomial in the parameters not to vanish.
    pub fn add_nonzero(
        &mut self,
        k: &ParameterField<'_, '_>,
        p: &MultivariateIntegerPolynomial,
    ) -> Result<(), Error> {
        if p.total_degree().unwrap_or(0) == 0 {
            return Ok(());
        }
        k.spend_factoring(p)?;
        for (factor, _) in p.factor(k.ctx.run()).map_err(polynomial_error)?.factors {
            if factor.total_degree().unwrap_or(0) == 0 {
                continue;
            }
            let negative = factor.leading_term().is_some_and(|(_, c)| c.is_negative());
            let factor = if negative { factor.negate() } else { factor };
            if !self.nonzero.contains(&factor) {
                self.nonzero.push(factor);
            }
        }
        Ok(())
    }

    /// A constant that is written down.
    pub fn add_constant(&mut self, k: &ParameterField<'_, '_>, a: &Constant) -> Result<(), Error> {
        self.add_nonzero(k, &a.denominator)
    }

    /// A polynomial with coefficients that are written down.
    pub fn add_coefficients(
        &mut self,
        k: &ParameterField<'_, '_>,
        p: &Polynomial<Constant>,
    ) -> Result<(), Error> {
        for c in p.coefficients() {
            self.add_constant(k, c)?;
        }
        Ok(())
    }

    /// A nonzero polynomial in the index that is divided by, up to a factor
    /// in the parameters.
    pub fn add_divisor(
        &mut self,
        k: &ParameterField<'_, '_>,
        p: &Polynomial<Constant>,
    ) -> Result<(), Error> {
        for (factor, _) in k.factor(p)? {
            self.add_irreducible(k, &factor)?;
        }
        Ok(())
    }

    /// A divisor as it occurs in the terms of the sum: where its factor in
    /// the parameters vanishes, no term is defined, also when that factor
    /// cancels later.
    pub fn add_written_divisor(
        &mut self,
        k: &ParameterField<'_, '_>,
        p: &Polynomial<Constant>,
    ) -> Result<(), Error> {
        let (content, _) = split_content(k, p)?;
        self.add_nonzero(k, &content.numerator)?;
        self.add_divisor(k, p)
    }

    fn add_irreducible(
        &mut self,
        k: &ParameterField<'_, '_>,
        own: &Polynomial<Constant>,
    ) -> Result<(), Error> {
        let (_, primitive) = split_content(k, own)?;
        // Without parameters, its roots are known and were looked at.
        if primitive.coefficients().iter().all(|c| k.is_constant(c)) {
            return Ok(());
        }
        let mut kept = Vec::with_capacity(self.without_roots.len() + 1);
        for old in &self.without_roots {
            let other = polynomial::monic(k, old)?;
            // own(n) = other(n + h): a root of `own` is h below one of
            // `other`, so for h ≥ 0 nothing is new.
            match distance(k, own, &other)? {
                Some(h) if h >= 0 => return Ok(()),
                Some(_) => {}
                None => kept.push(old.clone()),
            }
        }
        kept.push(primitive);
        self.without_roots = kept;
        Ok(())
    }

    /// A function of the index that is written in its cleared form.
    pub fn add_fraction(
        &mut self,
        k: &ParameterField<'_, '_>,
        a: &Fraction<Constant>,
    ) -> Result<(), Error> {
        let form = cleared(k, a)?;
        self.add_constant(k, &form.factor)?;
        self.add_divisor(k, &form.denominator)
    }

    /// An element of a tower as it is written: its coefficients, and the
    /// gamma functions of the products that occur. These are at the roots
    /// of numerator and denominator, which are divided by the leading
    /// coefficients, and have no poles where no root is an integer of the
    /// range.
    pub fn add_element(
        &mut self,
        tower: &Tower<'_, Constants<'_, '_>>,
        e: &Element<Constant>,
    ) -> Result<(), Error> {
        let k = tower.functions.constants;
        for (key, coefficient) in e.terms() {
            self.add_fraction(k, coefficient)?;
            for (ratio, exponent) in tower.products().iter().zip(&key.products) {
                if *exponent == 0 {
                    continue;
                }
                let form = cleared(k, ratio)?;
                self.add_constant(k, &form.factor)?;
                if *exponent < 0 {
                    self.add_nonzero(k, &form.factor.numerator)?;
                }
                for side in [&form.numerator, &form.denominator] {
                    self.add_nonzero(k, &side.leading_coefficient(k).numerator)?;
                    self.add_divisor(k, side)?;
                }
            }
        }
        Ok(())
    }

    /// An element whose limit at infinity was taken from the coefficients
    /// of its highest powers, which then have to stay the highest.
    pub fn add_limit(
        &mut self,
        k: &ParameterField<'_, '_>,
        e: &Element<Constant>,
    ) -> Result<(), Error> {
        for (_, coefficient) in e.terms() {
            self.add_coefficients(k, &coefficient.numerator)?;
            self.add_coefficients(k, &coefficient.denominator)?;
        }
        Ok(())
    }

    pub fn add_polygamma_sum(
        &mut self,
        k: &ParameterField<'_, '_>,
        sum: &PolygammaSum<Constant>,
    ) -> Result<(), Error> {
        for part in &sum.parts {
            self.add_coefficients(k, &part.modulus)?;
            for c in &part.coefficients {
                self.add_coefficients(k, c)?;
            }
        }
        Ok(())
    }

    pub fn add_series_value(
        &mut self,
        k: &ParameterField<'_, '_>,
        value: &Value<Constant>,
    ) -> Result<(), Error> {
        self.add_constant(k, &value.scale)?;
        for (base, exponent) in &value.powers {
            self.add_constant(k, base)?;
            self.add_constant(k, exponent)?;
        }
        for (argument, _) in &value.gammas {
            self.add_constant(k, argument)?;
        }
        for (base, count, _) in &value.pochhammers {
            self.add_constant(k, base)?;
            self.add_constant(k, count)?;
        }
        match &value.exponential {
            Some(exponent) => self.add_constant(k, exponent),
            None => Ok(()),
        }
    }

    pub fn include(&mut self, k: &ParameterField<'_, '_>, other: &Validity) -> Result<(), Error> {
        for p in &other.nonzero {
            self.add_nonzero(k, p)?;
        }
        for p in &other.without_roots {
            self.add_divisor(k, p)?;
        }
        Ok(())
    }

    /// Without the conditions on parameters that follow from the others: a
    /// polynomial in the index without a root from `from` on is not zero at
    /// each of the first indices, and neither is a factor of such a value.
    pub fn without_implied(mut self, k: &ParameterField<'_, '_>, from: i64) -> Result<Self, Error> {
        let mut values = Vec::new();
        for p in &self.without_roots {
            for step in 0..FIRST {
                let Some(at) = from.checked_add(step) else {
                    break;
                };
                values.push(polynomial::evaluate(k, p, &k.integer(at)?)?);
            }
        }
        let mut kept = Vec::with_capacity(self.nonzero.len());
        for p in self.nonzero {
            k.check()?;
            let below = k.inverse(&k.polynomial_fraction(p.clone(), k.one().denominator)?)?;
            let mut implied = false;
            for value in &values {
                // p divides the value, up to a number.
                let quotient = k.multiply(value, &below)?;
                if quotient.denominator.total_degree().unwrap_or(0) == 0 {
                    implied = true;
                    break;
                }
            }
            if !implied {
                kept.push(p);
            }
        }
        self.nonzero = kept;
        Ok(self)
    }
}
