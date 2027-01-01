//! Gröbner bases for all values of parameters: finitely many cases that
//! cover every point, a comprehensive Gröbner system.
//!
//! **Theorem** (Kapur, Sun, and Wang, "A new algorithm for computing
//! comprehensive Gröbner systems", ISSAC 2010, theorem 4.3; the idea is that
//! of Suzuki and Sato, "A simple algorithm to compute comprehensive Gröbner
//! bases using Gröbner bases", ISSAC 2006). Let `G` be a Gröbner basis of `F`
//! in `Q[x, a]` for an order in which each `x` is larger than all monomials in
//! the parameters `a`. Let `E` be the elements of `G` without any `x`, and
//! choose from the others a subset `M` whose leading monomials in `x` are
//! minimal, one for each of the minimal ones. At a point where all of `E` are
//! 0 and no leading coefficient of `M` is, `M` is a Gröbner basis of the ideal
//! of `F` at this point.
//!
//! Where an element of `E` is not 0, `F` has no common zero, and the ideal is
//! the whole ring. Where a leading coefficient `h` is 0, the same is done for
//! `F` and `h`. This ends: `G` is reduced, so `h` is not in the ideal of `E`,
//! and the ideals of the equations along a branch grow.
//!
//! The lexicographic order has the property that the theorem needs. The
//! points may have coordinates in any field that contains the rationals.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;

use crate::{Monomial, MonomialOrder, MultivariateIntegerPolynomial, PolynomialError};

use super::integer_ring;
use super::parameters::value_at;

type Polynomial = MultivariateIntegerPolynomial;

const ORDER: MonomialOrder = MonomialOrder::Lexicographic;

/// A Gröbner basis where all `equations` are 0 and none of `nonzero` is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GroebnerCase {
    /// Polynomials in the parameters.
    pub equations: Vec<MultivariateIntegerPolynomial>,
    /// Polynomials in the parameters.
    pub nonzero: Vec<MultivariateIntegerPolynomial>,
    /// Polynomials in all variables. With values for the parameters they are
    /// a minimal Gröbner basis of the given ideal with these values, by
    /// decreasing leading monomial; their tails need not be reduced.
    pub basis: Vec<MultivariateIntegerPolynomial>,
}

impl GroebnerCase {
    /// Whether it is the case for these values.
    #[doc(hidden)]
    pub fn applies_at(&self, values: &[Rational], run: &Run) -> Result<bool, PolynomialError> {
        for (conditions, zero) in [(&self.equations, true), (&self.nonzero, false)] {
            for condition in conditions {
                if condition.variable_count() != values.len() {
                    return Err(PolynomialError::DifferentRings);
                }
                if value_at(condition, values, run)?.is_zero() != zero {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }
}

impl MultivariateIntegerPolynomial {
    /// Gröbner bases of the ideal of `polynomials` for all values of their
    /// last `parameters` variables, in the lexicographic order of the others,
    /// whatever the order of the polynomials is.
    ///
    /// Exactly one case applies at each point, with rational, real, or complex
    /// coordinates, and its basis generates the same ideal as the polynomials
    /// do there. Each case applies at some point with algebraic coordinates,
    /// though perhaps at no real one. There can be very many cases. Without any
    /// polynomial the ring is not known, and there is no case; the polynomial
    /// 0 gives the one case of the ideal 0.
    #[doc(hidden)]
    pub fn groebner_basis_cases(
        polynomials: &[MultivariateIntegerPolynomial],
        parameters: usize,
        run: &Run,
    ) -> Result<Vec<GroebnerCase>, PolynomialError> {
        let Some((count, _)) = integer_ring(polynomials)? else {
            return Ok(Vec::new());
        };
        let Some(variables) = count.checked_sub(parameters) else {
            return Err(PolynomialError::DifferentRings);
        };
        let given: Vec<Polynomial> = polynomials.iter().map(|f| f.with_order(ORDER)).collect();
        let mut cases = Vec::new();
        // The conditions of the branches still to be treated, the next one
        // last.
        let mut waiting = vec![Conditions::default()];
        while let Some(conditions) = waiting.pop() {
            run.check()?;
            if conditions.exclude_each_other(parameters, run)? {
                continue;
            }
            let mut inputs = given.clone();
            for equation in &conditions.equations {
                inputs.push(with_variables(equation, variables)?);
            }
            let basis = Polynomial::groebner_basis(&inputs, run)?;
            let (mut equations, mut others) = (Vec::new(), Vec::new());
            for element in basis {
                match in_parameters(&element, variables)? {
                    Some(equation) => equations.push(equation),
                    None => others.push(element),
                }
            }
            // The ideal is everything where one of the equations fails. The
            // first one that does tells these cases apart.
            let mut before = conditions.clone();
            for equation in &equations {
                let mut fails = before.clone();
                fails.require_nonzero(equation);
                if !fails.exclude_each_other(parameters, run)? {
                    let one = Polynomial::constant(count, ORDER, Integer::ONE);
                    cases.push(fails.case(vec![one]));
                }
                before.require_zero(equation);
            }
            let own = Conditions {
                equations,
                nonzero: conditions.nonzero,
            };
            if own.exclude_each_other(parameters, run)? {
                continue;
            }
            let mut branches = Vec::new();
            let mut regular = own.clone();
            let minimal = minimal(others, variables);
            for element in &minimal {
                let leading = leading_coefficient(element, variables)?;
                if is_constant(&leading) || regular.nonzero.contains(&leading) {
                    continue;
                }
                let mut branch = regular.clone();
                branch.require_zero(&leading);
                branches.push(branch);
                regular.require_nonzero(&leading);
            }
            if !regular.exclude_each_other(parameters, run)? {
                cases.push(regular.case(minimal));
            }
            waiting.extend(branches.into_iter().rev());
        }
        Ok(cases)
    }
}

/// Polynomials in the parameters that are zero, and others that are not.
#[derive(Clone, Default)]
struct Conditions {
    equations: Vec<Polynomial>,
    nonzero: Vec<Polynomial>,
}

impl Conditions {
    fn require_zero(&mut self, polynomial: &Polynomial) {
        if !self.equations.contains(polynomial) {
            self.equations.push(polynomial.clone());
        }
    }

    /// A number other than 0 is no condition.
    fn require_nonzero(&mut self, polynomial: &Polynomial) {
        if !is_constant(polynomial) && !self.nonzero.contains(polynomial) {
            self.nonzero.push(polynomial.clone());
        }
    }

    fn case(self, basis: Vec<Polynomial>) -> GroebnerCase {
        GroebnerCase {
            equations: self.equations,
            nonzero: self.nonzero,
            basis,
        }
    }

    /// Whether no point with algebraic coordinates satisfies them. By
    /// Hilbert's theorem of zeros that is so exactly when the equations and
    /// `s n - 1`, for a new variable `s` and the product `n` of the others,
    /// generate everything (Cox, Little, and O'Shea, section 4.2).
    fn exclude_each_other(&self, parameters: usize, run: &Run) -> Result<bool, PolynomialError> {
        if self.equations.is_empty() {
            // None of `nonzero` is the zero polynomial.
            return Ok(false);
        }
        let count = parameters + 1;
        let mut inputs = Vec::with_capacity(self.equations.len() + 1);
        for equation in &self.equations {
            inputs.push(with_variables(equation, 1)?);
        }
        if !self.nonzero.is_empty() {
            let new = Monomial::variable(count, 0).expect("there is a variable");
            let mut product = Polynomial::new(count, ORDER, vec![(new, Integer::ONE)])?;
            for factor in &self.nonzero {
                product = product.multiply(&with_variables(factor, 1)?, run)?;
            }
            let one = Polynomial::constant(count, ORDER, Integer::ONE);
            inputs.push(product.add(&one.negate())?);
        }
        let basis = Polynomial::groebner_basis(&inputs, run)?;
        Ok(matches!(&basis[..], [element] if is_constant(element)))
    }
}

fn is_constant(polynomial: &Polynomial) -> bool {
    polynomial.total_degree() == Some(0)
}

/// A polynomial in the parameters as one in more variables before them.
fn with_variables(
    polynomial: &Polynomial,
    variables: usize,
) -> Result<Polynomial, PolynomialError> {
    let mut terms = Vec::with_capacity(polynomial.terms().len());
    for (monomial, coefficient) in polynomial.terms() {
        let mut exponents = vec![0; variables];
        exponents.extend_from_slice(monomial.exponents());
        terms.push((Monomial::new(exponents), coefficient.clone()));
    }
    Polynomial::new(variables + polynomial.variable_count(), ORDER, terms)
}

/// The coefficient of the leading monomial in the variables, whose terms come
/// first in the lexicographic order.
fn leading_coefficient(
    polynomial: &Polynomial,
    variables: usize,
) -> Result<Polynomial, PolynomialError> {
    let own = |term: &(Monomial, Integer)| term.0.exponents()[..variables].to_vec();
    let parameters = polynomial.variable_count() - variables;
    let first = polynomial.terms().first().map(own);
    let terms = polynomial
        .terms()
        .iter()
        .take_while(|&term| Some(own(term)) == first)
        .map(|(monomial, coefficient)| {
            let exponents = &monomial.exponents()[variables..];
            (Monomial::from_slice(exponents), coefficient.clone())
        })
        .collect();
    Polynomial::new(parameters, ORDER, terms)
}

/// The polynomial in the parameters alone, if it is one.
fn in_parameters(
    polynomial: &Polynomial,
    variables: usize,
) -> Result<Option<Polynomial>, PolynomialError> {
    // The leading monomial is the largest one.
    let leading = polynomial.leading_term();
    if leading.is_some_and(|term| term.0.exponents()[..variables].iter().any(|&e| e > 0)) {
        return Ok(None);
    }
    leading_coefficient(polynomial, variables).map(Some)
}

/// The elements whose leading monomials in the variables are minimal, one for
/// each of these. The elements decrease, and so does the result.
fn minimal(elements: Vec<Polynomial>, variables: usize) -> Vec<Polynomial> {
    let lead = |element: &Polynomial| -> Vec<u32> {
        let leading = element.leading_term().expect("no element is 0");
        leading.0.exponents()[..variables].to_vec()
    };
    let mut chosen: Vec<(Vec<u32>, Polynomial)> = Vec::new();
    // A divisor of a monomial comes after it, so go backwards.
    for element in elements.into_iter().rev() {
        let own = lead(&element);
        let divides = |other: &[u32]| other.iter().zip(&own).all(|(a, b)| a <= b);
        if !chosen.iter().any(|(other, _)| divides(other)) {
            chosen.push((own, element));
        }
    }
    chosen
        .into_iter()
        .rev()
        .map(|(_, element)| element)
        .collect()
}
