//! Factoring the Rothstein–Trager resultant over the coefficient field.

use verin_kernel::{Error, Integer, Rational};
use verin_polynomials::{
    Monomial, MonomialOrder, MultivariateIntegerPolynomial, RationalPolynomial,
};

use crate::field::{Field, ParameterField, ParameterFraction, RationalField};
use crate::polynomial::Polynomial;
use crate::polynomial_error;

pub(crate) trait Factoring: Field {
    /// The distinct monic irreducible factors of positive degree of a
    /// nonzero `p`.
    fn irreducible_factors(
        &self,
        p: &Polynomial<Self::Element>,
    ) -> Result<Vec<Polynomial<Self::Element>>, Error>;

    /// Direct residues when the denominator splits into linear poles.
    fn linear_pole_terms(
        &self,
        _a: &Polynomial<Self::Element>,
        _d: &Polynomial<Self::Element>,
        _derivative: &Polynomial<Self::Element>,
    ) -> Result<Option<Vec<super::LogarithmTerm<Self::Element>>>, Error> {
        Ok(None)
    }

    /// Runs `body` without collecting conditions on the parameters (for
    /// intermediate values that never reach the answer).
    fn without_conditions<R>(&self, body: impl FnOnce() -> R) -> R {
        body()
    }
}

impl Factoring for RationalField<'_, '_> {
    fn linear_pole_terms(
        &self,
        a: &Polynomial<Rational>,
        d: &Polynomial<Rational>,
        derivative: &Polynomial<Rational>,
    ) -> Result<Option<Vec<super::LogarithmTerm<Rational>>>, Error> {
        super::linear_poles::terms(self, a, d, derivative)
    }

    fn irreducible_factors(
        &self,
        p: &Polynomial<Rational>,
    ) -> Result<Vec<Polynomial<Rational>>, Error> {
        let rational = RationalPolynomial::new(p.coefficients().to_vec());
        let factorization = rational.factor(self.ctx.run()).map_err(polynomial_error)?;
        let mut factors = Vec::new();
        for (factor, _) in factorization.factors {
            if factor.degree().unwrap_or(0) > 0 {
                factors.push(Polynomial::new(self, factor.coefficients().to_vec()));
            }
        }
        Ok(factors)
    }
}

impl Factoring for ParameterField<'_, '_> {
    /// Square-free factors of degree 1 and 2 are kept unfactored: the
    /// logarithmic part is correct for any square-free `q` whose gcd
    /// meets no zero divisor of `K[t]/(q)` (each step then holds at every
    /// root), and an extension that does meet one is refused
    /// ([`crate::field::not_a_field`]). Higher degrees are factored.
    fn irreducible_factors(
        &self,
        p: &Polynomial<ParameterFraction>,
    ) -> Result<Vec<Polynomial<ParameterFraction>>, Error> {
        let mut factors = Vec::new();
        for factor in crate::polynomial::square_free(self, p)? {
            match factor.degree_or_zero() {
                0 => {}
                1 | 2 => factors.push(factor),
                _ => factors.extend(self.factor_over_integers(&factor)?),
            }
        }
        Ok(factors)
    }

    fn without_conditions<R>(&self, body: impl FnOnce() -> R) -> R {
        let before = self.recording.replace(false);
        let result = body();
        self.recording.set(before);
        result
    }
}

impl ParameterField<'_, '_> {
    /// Factors by clearing denominators and factoring in `t` and the
    /// parameters together.
    pub(crate) fn factor_over_integers(
        &self,
        p: &Polynomial<ParameterFraction>,
    ) -> Result<Vec<Polynomial<ParameterFraction>>, Error> {
        let run = self.ctx.run();
        let count = self.count + 1;
        let order = MonomialOrder::Lexicographic;
        // Clear denominators: multiply every coefficient by the product of
        // the distinct denominators.
        let mut denominators: Vec<&MultivariateIntegerPolynomial> = Vec::new();
        for c in p.coefficients() {
            if !denominators.contains(&&c.denominator) {
                denominators.push(&c.denominator);
            }
        }
        let mut common = MultivariateIntegerPolynomial::constant(self.count, order, Integer::ONE);
        for denominator in &denominators {
            common = common
                .multiply(denominator, run)
                .map_err(polynomial_error)?;
        }
        // Variable 0 is t, then the parameters.
        let mut terms = Vec::new();
        for (power, c) in p.coefficients().iter().enumerate() {
            let scale = common
                .divide_exact(&c.denominator, run)
                .map_err(polynomial_error)?;
            let numerator = c
                .numerator
                .multiply(&scale, run)
                .map_err(polynomial_error)?;
            for (monomial, value) in numerator.terms() {
                let mut exponents = vec![power as u32];
                exponents.extend_from_slice(monomial.exponents());
                terms.push((Monomial::new(exponents), value.clone()));
            }
        }
        let whole =
            MultivariateIntegerPolynomial::new(count, order, terms).map_err(polynomial_error)?;
        let factorization = whole.factor(run).map_err(polynomial_error)?;
        let mut factors = Vec::new();
        for (factor, _) in factorization.factors {
            // Coefficients in t, each a polynomial in the parameters.
            let mut coefficients: Vec<Vec<(Monomial, Integer)>> = Vec::new();
            for (monomial, value) in factor.terms() {
                let exponents = monomial.exponents();
                let power = exponents[0] as usize;
                if coefficients.len() <= power {
                    coefficients.resize(power + 1, Vec::new());
                }
                coefficients[power].push((Monomial::from_slice(&exponents[1..]), value.clone()));
            }
            if coefficients.len() <= 1 {
                continue;
            }
            let mut elements = Vec::with_capacity(coefficients.len());
            for terms in coefficients {
                let numerator = MultivariateIntegerPolynomial::new(self.count, order, terms)
                    .map_err(polynomial_error)?;
                let one = MultivariateIntegerPolynomial::constant(self.count, order, Integer::ONE);
                elements.push(self.polynomial_fraction(numerator, one)?);
            }
            let polynomial = Polynomial::new(self, elements);
            factors.push(crate::polynomial::monic(self, &polynomial)?);
        }
        Ok(factors)
    }
}
