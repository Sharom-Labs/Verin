//! Polynomials over the parameters as polynomials with integer coefficients
//! in the variable and the parameters together: greatest common divisors
//! and factors there are those over the field, by Gauss's lemma. Euclid's
//! algorithm over the field would square the size of its coefficients from
//! step to step.

use verin_kernel::{Error, Integer, Rational};
use verin_polynomials::{Monomial, MultivariateIntegerPolynomial as Polynomial};

use super::parameters::{ORDER, ParameterField, ParameterFraction};
use super::{ConstantField, Field};
use crate::polynomial::{self, Polynomial as FieldPolynomial};
use crate::polynomial_error;

type Element = FieldPolynomial<ParameterFraction>;

impl ConstantField for ParameterField<'_, '_> {
    fn factor(&self, p: &Element) -> Result<Vec<(Element, usize)>, Error> {
        match p.degree_or_zero() {
            0 => return Ok(Vec::new()),
            1 => return Ok(vec![(polynomial::monic(self, p)?, 1)]),
            _ => {}
        }
        let whole = self.over_integers(p)?;
        self.spend_factoring(&whole)?;
        let found = whole.factor(self.ctx.run()).map_err(polynomial_error)?;
        let mut factors = Vec::with_capacity(found.factors.len());
        for (factor, multiplicity) in found.factors {
            let factor = self.over_field(&factor)?;
            if factor.degree_or_zero() > 0 {
                factors.push((factor, multiplicity));
            }
        }
        Ok(factors)
    }

    fn is_generic(&self) -> bool {
        self.count > 0
    }

    fn rational_value(&self, a: &ParameterFraction) -> Option<Rational> {
        self.as_rational(a)
    }

    /// Over the irreducible polynomials in the parameters, and a basis of
    /// coprime integers for what is left.
    fn exponents(&self, values: &[ParameterFraction]) -> Result<Option<Vec<Vec<i64>>>, Error> {
        let run = self.ctx.run();
        let mut primes: Vec<(Polynomial, Vec<i64>)> = Vec::new();
        let mut numbers = Vec::with_capacity(values.len());
        for (index, value) in values.iter().enumerate() {
            let mut contents = [Integer::ONE, Integer::ONE];
            for (slot, (part, sign)) in contents
                .iter_mut()
                .zip([(&value.numerator, 1), (&value.denominator, -1)])
            {
                self.spend_factoring(part)?;
                let found = part.factor(run).map_err(polynomial_error)?;
                *slot = found.content;
                for (factor, multiplicity) in found.factors {
                    if factor.leading_term().is_some_and(|(_, c)| c.is_negative()) {
                        return Ok(None);
                    }
                    let place = match primes.iter().position(|(prime, _)| *prime == factor) {
                        Some(place) => place,
                        None => {
                            primes.push((factor, vec![0; values.len()]));
                            primes.len() - 1
                        }
                    };
                    primes[place].1[index] += sign * multiplicity as i64;
                }
            }
            let [above, below] = contents;
            numbers.push(Rational::new(above, below, run)?);
        }
        let Some(mut rows) = super::scales::rational_exponents(self.ctx, &numbers)? else {
            return Ok(None);
        };
        rows.extend(primes.into_iter().map(|(_, row)| row));
        Ok(Some(rows))
    }

    fn is_negative(&self, a: &ParameterFraction) -> bool {
        a.numerator
            .leading_term()
            .is_some_and(|(_, c)| c.is_negative())
    }
}

impl ParameterField<'_, '_> {
    /// A nonzero multiple of `p` by an element of the field. Variable 0 is
    /// that of `p`, then come the parameters.
    fn over_integers(&self, p: &Element) -> Result<Polynomial, Error> {
        let run = self.ctx.run();
        let mut common = self.polynomial_constant(Integer::ONE);
        for c in p.coefficients() {
            // The least common multiple of the denominators.
            self.spend_common(&common, &c.denominator)?;
            let (_, _, rest) = common.gcd(&c.denominator, run).map_err(polynomial_error)?;
            common = self.product(&common, &rest)?;
        }
        let mut terms = Vec::new();
        for (power, c) in p.coefficients().iter().enumerate() {
            let scale = common
                .divide_exact(&c.denominator, run)
                .map_err(polynomial_error)?;
            let numerator = self.product(&c.numerator, &scale)?;
            for (monomial, value) in numerator.terms() {
                let mut exponents = vec![power as u32];
                exponents.extend_from_slice(monomial.exponents());
                terms.push((Monomial::new(exponents), value.clone()));
            }
        }
        Polynomial::new(self.count + 1, ORDER, terms).map_err(polynomial_error)
    }

    /// The monic polynomial over the field with the roots of `p`.
    fn over_field(&self, p: &Polynomial) -> Result<Element, Error> {
        let mut coefficients: Vec<Vec<(Monomial, Integer)>> = Vec::new();
        for (monomial, value) in p.terms() {
            let Some((&power, rest)) = monomial.exponents().split_first() else {
                return Err(crate::internal("a polynomial without its variable"));
            };
            let power = power as usize;
            if coefficients.len() <= power {
                coefficients.resize(power + 1, Vec::new());
            }
            coefficients[power].push((Monomial::from_slice(rest), value.clone()));
        }
        let mut elements = Vec::with_capacity(coefficients.len());
        for terms in coefficients {
            let numerator = Polynomial::new(self.count, ORDER, terms).map_err(polynomial_error)?;
            elements.push(ParameterFraction {
                numerator,
                denominator: self.polynomial_constant(Integer::ONE),
            });
        }
        polynomial::monic(self, &FieldPolynomial::new(self, elements))
    }

    /// The monic greatest common divisor.
    pub(super) fn gcd_over_integers(&self, a: &Element, b: &Element) -> Result<Element, Error> {
        if a.is_zero() {
            return polynomial::monic(self, b);
        }
        if b.is_zero() {
            return polynomial::monic(self, a);
        }
        if a.degree_or_zero() == 0 || b.degree_or_zero() == 0 {
            return Ok(FieldPolynomial::constant(self, self.one()));
        }
        let (a, b) = (self.over_integers(a)?, self.over_integers(b)?);
        self.spend_common(&a, &b)?;
        let (common, _, _) = a.gcd(&b, self.ctx.run()).map_err(polynomial_error)?;
        self.over_field(&common)
    }
}
