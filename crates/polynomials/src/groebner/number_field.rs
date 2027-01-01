//! Gröbner bases over a number field `Q[z]/(m)`.
//!
//! The coefficients are polynomials in the generator `z` of degree below that
//! of the irreducible polynomial `m`. Nothing here knows which root of `m`
//! the generator is: a basis over the field holds for each of them.
//!
//! Small systems are solved by Buchberger's algorithm with exact arithmetic.
//! Beyond a limit of counted work F4 takes over modulo primes
//! ([`f4::number_field_basis`]), with the exact proof of
//! [`certify`](super::certify). If it gives up, Buchberger's algorithm goes
//! on from where it was.

use std::collections::HashMap;

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;

use crate::{
    IntegerPolynomial, Monomial, MonomialOrder, MultivariateRationalPolynomial, PolynomialError,
    RationalPolynomial,
};

use super::algorithm::GroebnerAlgorithm;
use super::buchberger::{Computation, reduced_basis};
use super::coefficients::Coefficients;
use super::f4;
use super::sparse::{Sparse, compare};
use super::work::Meter;
use super::{convert, rational_ring};

/// The field as a ring of coefficients: residues of least degree.
pub(super) struct NumberField<'r> {
    /// Monic and irreducible.
    defining: RationalPolynomial,
    pub(super) run: &'r Run,
}

impl NumberField<'_> {
    fn new<'r>(
        defining: &IntegerPolynomial,
        run: &'r Run,
    ) -> Result<NumberField<'r>, PolynomialError> {
        let defining = RationalPolynomial::from_integer_polynomial(defining).make_monic(run)?;
        Ok(NumberField { defining, run })
    }

    pub(super) fn degree(&self) -> usize {
        self.defining.degree().unwrap_or(0)
    }

    fn reduced(&self, value: &RationalPolynomial) -> Result<RationalPolynomial, PolynomialError> {
        if value.degree() < self.defining.degree() {
            return Ok(value.clone());
        }
        Ok(value.divide_with_remainder(&self.defining, self.run)?.1)
    }

    fn product(
        &self,
        left: &RationalPolynomial,
        right: &RationalPolynomial,
    ) -> Result<RationalPolynomial, PolynomialError> {
        self.reduced(&left.multiply(right, self.run)?)
    }

    /// The inverse by the Euclidean algorithm for `m` and the value, which is
    /// coprime to `m` unless it is zero.
    fn inverse(&self, value: &RationalPolynomial) -> Result<RationalPolynomial, PolynomialError> {
        let run = self.run;
        // `remainder ≡ factor * value` modulo `m`, for both.
        let (mut last, mut remainder) = (self.defining.clone(), value.clone());
        let (mut before, mut factor) = (
            RationalPolynomial::zero(),
            RationalPolynomial::constant(Rational::ONE),
        );
        while remainder.degree().is_some_and(|degree| degree > 0) {
            let (quotient, next) = last.divide_with_remainder(&remainder, run)?;
            let combined = before.subtract(&quotient.multiply(&factor, run)?, run)?;
            (last, remainder) = (remainder, next);
            (before, factor) = (factor, combined);
        }
        if remainder.is_zero() {
            return Err(PolynomialError::NotInvertible);
        }
        let scale = remainder.leading_coefficient().reciprocal()?;
        self.reduced(&factor.scale(&scale, run)?)
    }

    /// `z^exponent`.
    fn power(&self, mut exponent: u32) -> Result<RationalPolynomial, PolynomialError> {
        let mut result = RationalPolynomial::constant(Rational::ONE);
        let mut square = self.reduced(&RationalPolynomial::variable())?;
        while exponent > 0 {
            if exponent & 1 == 1 {
                result = self.product(&result, &square)?;
            }
            exponent >>= 1;
            if exponent > 0 {
                square = self.product(&square, &square)?;
            }
        }
        Ok(result)
    }
}

impl Coefficients for NumberField<'_> {
    type Value = RationalPolynomial;
    const FIELD: bool = true;

    fn run(&self) -> &Run {
        self.run
    }

    fn is_zero(&self, value: &RationalPolynomial) -> bool {
        value.is_zero()
    }

    fn one(&self) -> RationalPolynomial {
        RationalPolynomial::constant(Rational::ONE)
    }

    fn elimination(
        &self,
        a: &RationalPolynomial,
        b: &RationalPolynomial,
    ) -> Result<(Option<RationalPolynomial>, RationalPolynomial), PolynomialError> {
        Ok((None, self.divide_exact(a, b)?))
    }

    fn scale(
        &self,
        s: Option<&RationalPolynomial>,
        x: &RationalPolynomial,
    ) -> Result<RationalPolynomial, PolynomialError> {
        match s {
            None => Ok(x.clone()),
            Some(s) => self.product(s, x),
        }
    }

    fn negate(&self, value: &RationalPolynomial) -> RationalPolynomial {
        value.negate()
    }

    fn scaled_sum(
        &self,
        s: Option<&RationalPolynomial>,
        x: &RationalPolynomial,
        t: &RationalPolynomial,
        y: &RationalPolynomial,
    ) -> Result<RationalPolynomial, PolynomialError> {
        let right = t.multiply(y, self.run)?;
        let sum = match s {
            None => x.add(&right, self.run)?,
            Some(s) => s.multiply(x, self.run)?.add(&right, self.run)?,
        };
        self.reduced(&sum)
    }

    fn normalizer(
        &self,
        coefficients: &[RationalPolynomial],
    ) -> Result<Option<RationalPolynomial>, PolynomialError> {
        match coefficients.first() {
            Some(leading) if *leading != self.one() => Ok(Some(self.inverse(leading)?)),
            _ => Ok(None),
        }
    }

    fn divisor(
        &self,
        _: &[RationalPolynomial],
    ) -> Result<Option<RationalPolynomial>, PolynomialError> {
        Ok(None)
    }

    fn divide_exact(
        &self,
        x: &RationalPolynomial,
        d: &RationalPolynomial,
    ) -> Result<RationalPolynomial, PolynomialError> {
        if *d == self.one() {
            return Ok(x.clone());
        }
        self.product(x, &self.inverse(d)?)
    }
}

impl MultivariateRationalPolynomial {
    /// The reduced Gröbner basis over the number field `Q[z]/(defining)` of
    /// the ideal that `polynomials` generate. Their last variable is `z`; the
    /// monomial order is that of the others. The basis consists of
    /// polynomials whose leading coefficient is 1 and whose degree in `z` is
    /// less than that of `defining`, by decreasing leading monomial.
    ///
    /// It holds for each root of `defining` in the place of `z`, since the
    /// conjugate fields are isomorphic. [`PolynomialError::NotInvertible`] if
    /// `defining` is not irreducible over the rationals, and
    /// [`PolynomialError::Undecided`] if that is not decided.
    pub fn groebner_basis_over_number_field(
        polynomials: &[MultivariateRationalPolynomial],
        defining: &IntegerPolynomial,
        run: &Run,
    ) -> Result<Vec<MultivariateRationalPolynomial>, PolynomialError> {
        let basis = Self::groebner_basis_over_number_field_by(None, polynomials, defining, run)?;
        Ok(basis.expect("Buchberger's algorithm finishes"))
    }

    /// The same by one algorithm alone, for tests. `None` when F4 gives up.
    #[doc(hidden)]
    pub fn groebner_basis_over_number_field_by(
        algorithm: Option<GroebnerAlgorithm>,
        polynomials: &[MultivariateRationalPolynomial],
        defining: &IntegerPolynomial,
        run: &Run,
    ) -> Result<Option<Vec<MultivariateRationalPolynomial>>, PolynomialError> {
        let Some((count, order)) = rational_ring(polynomials)? else {
            return Ok(Some(Vec::new()));
        };
        if count == 0 {
            return Err(PolynomialError::DifferentRings);
        }
        if defining.degree().unwrap_or(0) == 0 {
            return Err(PolynomialError::NotInvertible);
        }
        let factorization = defining.factor(run)?;
        if !matches!(&factorization.factors[..], [(_, 1)]) {
            return Err(PolynomialError::NotInvertible);
        }
        let field = NumberField::new(defining, run)?;
        let mut inputs = Vec::with_capacity(polynomials.len());
        for polynomial in polynomials {
            let input = collected(&field, order, &convert::from_rational(polynomial)?)?;
            if !input.is_zero() {
                inputs.push(input);
            }
        }
        let defining = factorization.factors[0].0.coefficients();
        let Some(basis) = basis(algorithm, &field, &inputs, count, order, defining)? else {
            return Ok(None);
        };
        let polynomials = basis.iter().map(|element| expanded(element, order, run));
        polynomials.collect::<Result<_, _>>().map(Some)
    }
}

/// The reduced basis; `width` is the number of variables without `z`, and
/// one.
fn basis(
    algorithm: Option<GroebnerAlgorithm>,
    field: &NumberField<'_>,
    inputs: &[Sparse<RationalPolynomial>],
    width: usize,
    order: MonomialOrder,
    defining: &[Integer],
) -> Result<Option<Vec<Sparse<RationalPolynomial>>>, PolynomialError> {
    let mut exact = Computation::new(field, order, width, inputs, false);
    let meter = Meter::with_limit(GroebnerAlgorithm::head_start(
        algorithm,
        f4::LEAST_HEAD_START,
    ));
    while !meter.is_exhausted() {
        if let Some(basis) = exact.advance(&meter)? {
            return Ok(Some(basis.into_iter().map(|g| g.polynomial).collect()));
        }
    }
    // The proof needs an order that the exact reducer has for homogeneous
    // polynomials. From a basis in another graded order the one in the graded
    // lexicographic order is near.
    let between = match order {
        MonomialOrder::GradedLexicographic => MonomialOrder::GradedReverseLexicographic,
        _ => order,
    };
    let reordered: Vec<_> = inputs.iter().map(|f| f.reordered(between)).collect();
    let found = f4::number_field_basis(field, &reordered, width, between, defining)?;
    let result = match found {
        Some(basis) if between == order => return Ok(Some(basis)),
        Some(basis) => {
            let generators: Vec<_> = basis.iter().map(|g| g.reordered(order)).collect();
            reduced_basis(field, order, width, &generators, false)?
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

/// The polynomial in the variables before the last one, whose powers go into
/// the coefficients.
fn collected(
    field: &NumberField<'_>,
    order: MonomialOrder,
    polynomial: &Sparse<Rational>,
) -> Result<Sparse<RationalPolynomial>, PolynomialError> {
    let width = polynomial.width - 1;
    let mut powers: HashMap<u32, RationalPolynomial> = HashMap::new();
    let mut terms: HashMap<Vec<u32>, RationalPolynomial> = HashMap::new();
    for index in 0..polynomial.len() {
        field.run.check()?;
        let mut row = polynomial.row(index).to_vec();
        let exponent = row[width];
        row[0] -= exponent;
        row.truncate(width);
        let power = match powers.get(&exponent) {
            Some(power) => power.clone(),
            None => {
                let power = field.power(exponent)?;
                powers.insert(exponent, power.clone());
                power
            }
        };
        let term = power.scale(&polynomial.coefficients[index], field.run)?;
        let sum = terms.entry(row).or_insert_with(RationalPolynomial::zero);
        *sum = sum.add(&term, field.run)?;
    }
    let mut terms: Vec<_> = terms.into_iter().filter(|term| !term.1.is_zero()).collect();
    terms.sort_by(|a, b| compare(order, &b.0, &a.0));
    let mut result = Sparse::with_capacity(width, terms.len());
    for (row, coefficient) in terms {
        result.push(&row, coefficient);
    }
    Ok(result)
}

/// The inverse of [`collected`].
fn expanded(
    polynomial: &Sparse<RationalPolynomial>,
    order: MonomialOrder,
    run: &Run,
) -> Result<MultivariateRationalPolynomial, PolynomialError> {
    let mut terms = Vec::new();
    for (index, coefficient) in polynomial.coefficients.iter().enumerate() {
        for (power, value) in coefficient.coefficients().iter().enumerate() {
            if !value.is_zero() {
                let mut exponents = polynomial.row(index)[1..].to_vec();
                exponents.push(power as u32);
                terms.push((Monomial::new(exponents), value.clone()));
            }
        }
    }
    MultivariateRationalPolynomial::new(polynomial.width, order, terms, run)
}
