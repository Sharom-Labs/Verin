//! Gröbner bases with parameters: over the field `Q(a)` of rational functions
//! in some of the variables.
//!
//! The computation is free of fractions. Coefficients are polynomials in the
//! parameters with integer coefficients, and each element of the basis has no
//! common factor in them. As over a number field, Buchberger's algorithm has
//! a head start, and then F4 takes over with images at evaluation points
//! modulo primes ([`f4::parametric_basis`]) and an exact proof.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;

use crate::{
    Monomial, MonomialOrder, MultivariateIntegerPolynomial, MultivariateRationalPolynomial,
    PolynomialError,
};

use super::algorithm::GroebnerAlgorithm;
use super::buchberger::{Computation, reduced_basis};
use super::coefficients::Coefficients;
use super::f4;
use super::sparse::{Sparse, compare};
use super::work::Meter;
use super::{convert, integer_ring};

/// The order of the terms of a coefficient, which no result depends on.
pub(super) const INNER: MonomialOrder = MonomialOrder::Lexicographic;

/// The polynomials in the parameters, used without fractions.
pub(super) struct ParameterPolynomials<'r> {
    pub(super) parameters: usize,
    pub(super) run: &'r Run,
}

type Coefficient = MultivariateIntegerPolynomial;

impl ParameterPolynomials<'_> {
    fn is_one(&self, value: &Coefficient) -> bool {
        matches!(value.terms(), [(monomial, number)]
            if *number == Integer::ONE && monomial.total_degree() == 0)
    }

    fn is_minus_one(&self, value: &Coefficient) -> bool {
        self.is_one(&value.negate())
    }
}

impl Coefficients for ParameterPolynomials<'_> {
    type Value = Coefficient;
    const FIELD: bool = false;

    fn run(&self) -> &Run {
        self.run
    }

    fn is_zero(&self, value: &Coefficient) -> bool {
        value.is_zero()
    }

    fn one(&self) -> Coefficient {
        Coefficient::constant(self.parameters, INNER, Integer::ONE)
    }

    /// The bits of all its numbers, with one word for each monomial.
    fn leading_weight(&self, value: &Coefficient) -> u64 {
        if self.is_one(value) {
            return 1;
        }
        let terms = value.terms().iter();
        terms.map(|(_, number)| 64 + number.bit_length()).sum()
    }

    fn elimination(
        &self,
        a: &Coefficient,
        b: &Coefficient,
    ) -> Result<(Option<Coefficient>, Coefficient), PolynomialError> {
        if self.is_one(b) {
            return Ok((None, a.clone()));
        }
        let (_, t, s) = a.gcd(b, self.run)?;
        if self.is_one(&s) {
            return Ok((None, t));
        }
        if self.is_minus_one(&s) {
            return Ok((None, t.negate()));
        }
        Ok((Some(s), t))
    }

    fn scale(
        &self,
        s: Option<&Coefficient>,
        x: &Coefficient,
    ) -> Result<Coefficient, PolynomialError> {
        match s {
            None => Ok(x.clone()),
            Some(s) => s.multiply(x, self.run),
        }
    }

    fn negate(&self, value: &Coefficient) -> Coefficient {
        value.negate()
    }

    fn scaled_sum(
        &self,
        s: Option<&Coefficient>,
        x: &Coefficient,
        t: &Coefficient,
        y: &Coefficient,
    ) -> Result<Coefficient, PolynomialError> {
        let right = t.multiply(y, self.run)?;
        match s {
            None => x.add(&right),
            Some(s) => s.multiply(x, self.run)?.add(&right),
        }
    }

    fn normalizer(&self, _: &[Coefficient]) -> Result<Option<Coefficient>, PolynomialError> {
        Ok(None)
    }

    fn divisor(
        &self,
        coefficients: &[Coefficient],
    ) -> Result<Option<Coefficient>, PolynomialError> {
        let Some(leading) = coefficients.first() else {
            return Ok(None);
        };
        // The shortest ones first: the common factor is soon small.
        let mut order: Vec<&Coefficient> = coefficients.iter().collect();
        order.sort_by_key(|value| value.terms().len());
        let mut content = Coefficient::zero(self.parameters, INNER);
        for value in order {
            content = content.gcd(value, self.run)?.0;
            if self.is_one(&content) {
                break;
            }
        }
        let negative = |value: &Coefficient| {
            let lead = value.leading_term();
            lead.is_some_and(|(_, number)| number.is_negative())
        };
        if negative(leading) != negative(&content) {
            content = content.negate();
        }
        Ok((!self.is_one(&content)).then_some(content))
    }

    fn divide_exact(
        &self,
        x: &Coefficient,
        d: &Coefficient,
    ) -> Result<Coefficient, PolynomialError> {
        if x.is_zero() || self.is_one(d) {
            return Ok(x.clone());
        }
        x.divide_exact(d, self.run)
    }
}

/// A reduced Gröbner basis over the field of rational functions in the
/// parameters, and where its elements keep their leading monomials.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParametricGroebnerBasis {
    /// Polynomials in all variables, by decreasing leading monomial in those
    /// that are no parameters. As polynomials in these they have coefficients
    /// without a common factor.
    pub basis: Vec<MultivariateIntegerPolynomial>,
    /// The leading coefficients that are not numbers, each once, as
    /// polynomials in the parameters. See
    /// [`groebner_basis_with_parameters`](MultivariateIntegerPolynomial::groebner_basis_with_parameters).
    pub leading_coefficients: Vec<MultivariateIntegerPolynomial>,
    /// How many of the last variables are parameters.
    pub parameters: usize,
}

impl MultivariateIntegerPolynomial {
    /// The reduced Gröbner basis of the ideal of `polynomials` over the field
    /// of rational functions in their last `parameters` variables. The
    /// monomial order is that of the other variables.
    ///
    /// **What it says for given values of the parameters.** Where none of the
    /// `leading_coefficients` is 0 the elements are still a Gröbner basis of
    /// the ideal that they generate, with the same leading monomials, and
    /// that ideal *contains* the given polynomials: the divisions that prove
    /// both have only these denominators. The two ideals are equal outside
    /// the zeros of some further polynomial, which is not computed. There the
    /// given system has more solutions than the basis shows. So a solution
    /// that comes from the basis is always one of the system, but before
    /// saying that there are no others, ask
    /// [`ParametricGroebnerBasis::holds_at`]. For a finite list of bases that
    /// covers all values see [`groebner_basis_cases`](Self::groebner_basis_cases).
    pub fn groebner_basis_with_parameters(
        polynomials: &[MultivariateIntegerPolynomial],
        parameters: usize,
        run: &Run,
    ) -> Result<ParametricGroebnerBasis, PolynomialError> {
        let basis = Self::groebner_basis_with_parameters_by(None, polynomials, parameters, run)?;
        Ok(basis.expect("Buchberger's algorithm finishes"))
    }

    /// The same by one algorithm alone, for tests. `None` when F4 gives up.
    #[doc(hidden)]
    pub fn groebner_basis_with_parameters_by(
        algorithm: Option<GroebnerAlgorithm>,
        polynomials: &[MultivariateIntegerPolynomial],
        parameters: usize,
        run: &Run,
    ) -> Result<Option<ParametricGroebnerBasis>, PolynomialError> {
        let Some((count, order)) = integer_ring(polynomials)? else {
            return Ok(Some(ParametricGroebnerBasis {
                basis: Vec::new(),
                leading_coefficients: Vec::new(),
                parameters,
            }));
        };
        let Some(variables) = count.checked_sub(parameters) else {
            return Err(PolynomialError::DifferentRings);
        };
        let ring = ParameterPolynomials { parameters, run };
        let mut inputs = Vec::with_capacity(polynomials.len());
        for polynomial in polynomials {
            if !polynomial.is_zero() {
                let sparse = convert::from_integer(polynomial)?;
                inputs.push(collected(&ring, order, variables, &sparse)?);
            }
        }
        let Some(elements) = basis(algorithm, &ring, &inputs, variables + 1, order)? else {
            return Ok(None);
        };
        let mut result = Vec::with_capacity(elements.len());
        let mut leading: Vec<MultivariateIntegerPolynomial> = Vec::new();
        for element in &elements {
            result.push(expanded(element, count, order)?);
            let lead = element.coefficients[0].with_order(order);
            if lead.total_degree().unwrap_or(0) > 0 && !leading.contains(&lead) {
                leading.push(lead);
            }
        }
        Ok(Some(ParametricGroebnerBasis {
            basis: result,
            leading_coefficients: leading,
            parameters,
        }))
    }
}

impl ParametricGroebnerBasis {
    /// Whether the basis with these values of the parameters generates the
    /// same ideal as `polynomials`, from which it was computed, do with them.
    /// The answer is exact; it takes two Gröbner bases without parameters.
    pub fn holds_at(
        &self,
        polynomials: &[MultivariateIntegerPolynomial],
        values: &[Rational],
        run: &Run,
    ) -> Result<bool, PolynomialError> {
        if values.len() != self.parameters {
            return Err(PolynomialError::DifferentRings);
        }
        let given = specialized(polynomials, values, run)?;
        let found = specialized(&self.basis, values, run)?;
        let nonzero = |values: &[MultivariateRationalPolynomial]| -> Vec<_> {
            values.iter().filter(|f| !f.is_zero()).cloned().collect()
        };
        let (given, found) = (nonzero(&given), nonzero(&found));
        Ok(MultivariateRationalPolynomial::groebner_basis(&given, run)?
            == MultivariateRationalPolynomial::groebner_basis(&found, run)?)
    }
}

/// The value of a term.
fn term_at(
    coefficient: &Integer,
    exponents: &[u32],
    values: &[Rational],
    run: &Run,
) -> Result<Rational, PolynomialError> {
    let mut result = Rational::from_integer(coefficient.clone());
    for (&exponent, base) in exponents.iter().zip(values) {
        result = result.multiply(&base.power(i64::from(exponent), run)?, run)?;
    }
    Ok(result)
}

/// The value of a polynomial in as many variables as there are values.
pub(super) fn value_at(
    polynomial: &MultivariateIntegerPolynomial,
    values: &[Rational],
    run: &Run,
) -> Result<Rational, PolynomialError> {
    let mut sum = Rational::ZERO;
    for (monomial, coefficient) in polynomial.terms() {
        run.check()?;
        let term = term_at(coefficient, monomial.exponents(), values, run)?;
        sum = sum.add(&term, run)?;
    }
    Ok(sum)
}

/// The polynomials with values for their last variables.
fn specialized(
    polynomials: &[MultivariateIntegerPolynomial],
    values: &[Rational],
    run: &Run,
) -> Result<Vec<MultivariateRationalPolynomial>, PolynomialError> {
    let mut result = Vec::with_capacity(polynomials.len());
    for polynomial in polynomials {
        let Some(variables) = polynomial.variable_count().checked_sub(values.len()) else {
            return Err(PolynomialError::DifferentRings);
        };
        let mut terms = Vec::with_capacity(polynomial.terms().len());
        for (monomial, coefficient) in polynomial.terms() {
            run.check()?;
            let (own, parameters) = monomial.exponents().split_at(variables);
            let value = term_at(coefficient, parameters, values, run)?;
            terms.push((Monomial::from_slice(own), value));
        }
        let order = polynomial.order();
        result.push(MultivariateRationalPolynomial::new(
            variables, order, terms, run,
        )?);
    }
    Ok(result)
}

/// The reduced basis of nonzero polynomials.
fn basis(
    algorithm: Option<GroebnerAlgorithm>,
    ring: &ParameterPolynomials<'_>,
    inputs: &[Sparse<Coefficient>],
    width: usize,
    order: MonomialOrder,
) -> Result<Option<Vec<Sparse<Coefficient>>>, PolynomialError> {
    let mut exact = Computation::new(ring, order, width, inputs, false);
    let meter = Meter::with_limit(GroebnerAlgorithm::head_start(
        algorithm,
        f4::LEAST_HEAD_START,
    ));
    while !meter.is_exhausted() {
        if let Some(basis) = exact.advance(&meter)? {
            return Ok(Some(basis.into_iter().map(|g| g.polynomial).collect()));
        }
    }
    // As over a number field.
    let between = match order {
        MonomialOrder::GradedLexicographic => MonomialOrder::GradedReverseLexicographic,
        _ => order,
    };
    let reordered: Vec<_> = inputs.iter().map(|f| f.reordered(between)).collect();
    let result = match f4::parametric_basis(ring, &reordered, width, between)? {
        Some(basis) if between == order => return Ok(Some(basis)),
        Some(basis) => {
            let generators: Vec<_> = basis.iter().map(|g| g.reordered(order)).collect();
            reduced_basis(ring, order, width, &generators, false)?
        }
        None if GroebnerAlgorithm::excludes_buchberger(algorithm) => return Ok(None),
        None => {
            meter.allow(u64::MAX);
            exact
                .advance(&meter)?
                .expect("an unlimited computation finishes")
        }
    };
    Ok(Some(result.into_iter().map(|g| g.polynomial).collect()))
}

/// The polynomial in the first `variables` variables. The others go into the
/// coefficients.
fn collected(
    ring: &ParameterPolynomials<'_>,
    order: MonomialOrder,
    variables: usize,
    polynomial: &Sparse<Integer>,
) -> Result<Sparse<Coefficient>, PolynomialError> {
    let mut terms: Vec<(Vec<u32>, Monomial, Integer)> = Vec::with_capacity(polynomial.len());
    for index in 0..polynomial.len() {
        let (own, parameters) = polynomial.row(index).split_at(variables + 1);
        let mut row = own.to_vec();
        row[0] -= parameters.iter().sum::<u32>();
        let parameters = Monomial::from_slice(parameters);
        terms.push((row, parameters, polynomial.coefficients[index].clone()));
    }
    terms.sort_by(|a, b| compare(order, &b.0, &a.0));
    let mut result = Sparse::zero(variables + 1);
    for group in terms.chunk_by(|a, b| a.0 == b.0) {
        ring.run.check()?;
        let parts = group.iter().map(|term| (term.1.clone(), term.2.clone()));
        let coefficient = Coefficient::new(ring.parameters, INNER, parts.collect())?;
        result.push(&group[0].0, coefficient);
    }
    Ok(result)
}

/// The inverse of [`collected`].
fn expanded(
    polynomial: &Sparse<Coefficient>,
    count: usize,
    order: MonomialOrder,
) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
    let mut terms = Vec::new();
    for (index, coefficient) in polynomial.coefficients.iter().enumerate() {
        for (monomial, value) in coefficient.terms() {
            let mut exponents = polynomial.row(index)[1..].to_vec();
            exponents.extend_from_slice(monomial.exponents());
            terms.push((Monomial::new(exponents), value.clone()));
        }
    }
    MultivariateIntegerPolynomial::new(count, order, terms)
}
