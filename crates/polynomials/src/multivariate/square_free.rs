//! Square-free decomposition over the integers: Yun's algorithm in the
//! first variable present, with the content in that variable decomposed
//! recursively. The gcd's cofactors make every division exact.

use cedar_arithmetic::Integer;
use cedar_execution::Run;

use super::variables::{divide_coefficients, is_constant};
use super::{Monomial, MultivariateIntegerPolynomial};
use crate::PolynomialError;

type Factors = Vec<(MultivariateIntegerPolynomial, usize)>;

impl MultivariateIntegerPolynomial {
    /// `(c, [(f, m), ...])` with `self = c * Π f^m`: `c` an integer (the
    /// content, with the sign that makes the product match) and each `f`
    /// primitive, square-free, of positive degree, with a positive leading
    /// coefficient. Factors of one multiplicity are pairwise coprime;
    /// factors from the content in the first variable present come first,
    /// then increasing multiplicity. Zero gives `(0, [])`.
    pub fn square_free_decomposition(
        &self,
        run: &Run,
    ) -> Result<(Integer, Factors), PolynomialError> {
        let mut factors = Vec::new();
        let constant = decompose(self, &mut factors, run)?;
        Ok((constant, factors))
    }

    /// The content in `x_variable`: the gcd of the coefficients of its
    /// powers, with a positive leading coefficient (zero for zero).
    pub fn content_in(
        &self,
        variable: usize,
        run: &Run,
    ) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
        if variable >= self.variable_count() {
            return Err(PolynomialError::DifferentRings);
        }
        let mut content = MultivariateIntegerPolynomial::zero(self.variable_count(), self.order());
        for coefficient in coefficients_in(self, variable)? {
            run.check()?;
            content = content.gcd(&coefficient, run)?.0;
            if is_constant(&content) && content.terms()[0].1 == Integer::ONE {
                break;
            }
        }
        Ok(content)
    }
}

/// The coefficients of the powers of `x_variable`, free of it.
pub(crate) fn coefficients_in(
    polynomial: &MultivariateIntegerPolynomial,
    variable: usize,
) -> Result<Vec<MultivariateIntegerPolynomial>, PolynomialError> {
    let mut groups: Vec<(u32, Vec<(Monomial, Integer)>)> = Vec::new();
    for (monomial, coefficient) in polynomial.terms() {
        let power = monomial.exponents()[variable];
        let mut exponents = monomial.exponents().to_vec();
        exponents[variable] = 0;
        let term = (Monomial::new(exponents), coefficient.clone());
        match groups.iter_mut().find(|group| group.0 == power) {
            Some(group) => group.1.push(term),
            None => groups.push((power, vec![term])),
        }
    }
    groups.sort_by_key(|group| std::cmp::Reverse(group.0));
    let mut result = Vec::with_capacity(groups.len());
    for (_, terms) in groups {
        result.push(MultivariateIntegerPolynomial::new(
            polynomial.variable_count(),
            polynomial.order(),
            terms,
        )?);
    }
    Ok(result)
}

fn first_variable(polynomial: &MultivariateIntegerPolynomial) -> Option<usize> {
    let mut first: Option<usize> = None;
    for (monomial, _) in polynomial.terms() {
        if let Some(index) = monomial.exponents().iter().position(|&e| e > 0) {
            first = Some(first.map_or(index, |f| f.min(index)));
        }
    }
    first
}

fn degree_in(polynomial: &MultivariateIntegerPolynomial, variable: usize) -> u32 {
    let mut degree = 0;
    for (monomial, _) in polynomial.terms() {
        degree = degree.max(monomial.exponents()[variable]);
    }
    degree
}

fn decompose(
    polynomial: &MultivariateIntegerPolynomial,
    factors: &mut Factors,
    run: &Run,
) -> Result<Integer, PolynomialError> {
    run.check()?;
    let Some(variable) = first_variable(polynomial) else {
        return Ok(polynomial
            .terms()
            .first()
            .map_or(Integer::ZERO, |term| term.1.clone()));
    };
    let content = polynomial.content_in(variable, run)?;
    let (_, primitive, _) = polynomial.gcd(&content, run)?;
    let constant = decompose(&content, factors, run)?;
    let integer_content = primitive.content(run)?;
    let primitive = divide_coefficients(&primitive, &integer_content, run)?;
    let constant = constant.multiply(&integer_content, run)?;
    yun(&primitive, variable, factors, run)?;
    // The new factors multiply to `primitive` up to its leading sign.
    let negative = primitive
        .leading_term()
        .is_some_and(|term| term.1.is_negative());
    Ok(if negative {
        constant.negate()
    } else {
        constant
    })
}

fn yun(
    polynomial: &MultivariateIntegerPolynomial,
    variable: usize,
    factors: &mut Factors,
    run: &Run,
) -> Result<(), PolynomialError> {
    let derivative = polynomial.derivative(variable, run)?;
    let (_, mut rest, quotient) = polynomial.gcd(&derivative, run)?;
    let mut difference = quotient.subtract(&rest.derivative(variable, run)?)?;
    let mut multiplicity = 1;
    while degree_in(&rest, variable) > 0 {
        run.check()?;
        let (factor, next_rest, next_quotient) = rest.gcd(&difference, run)?;
        difference = next_quotient.subtract(&next_rest.derivative(variable, run)?)?;
        if !is_constant(&factor) {
            factors.push((factor, multiplicity));
        }
        rest = next_rest;
        multiplicity += 1;
    }
    Ok(())
}
