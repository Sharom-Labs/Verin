//! Rational functions of letters, `ℚ(a, b, …)`: the field of constants of
//! an integrand with letters, which are independent of each other and of
//! the variable.
//!
//! An element is a reduced fraction of integer polynomials whose
//! denominator has a positive leading coefficient, so equal elements are
//! equal data.
//!
//! **Values for the letters.** A computation over this field is a finite
//! sequence of field operations and of questions whether an element is
//! zero. At a point where no denominator vanishes and no element that was
//! found different from zero does, the same computation over ℚ takes the
//! same path, and its results are the values of the ones here. The field
//! records those elements, as the numerators of everything inverted and of
//! everything asked about, and the denominators of its inputs, so a statement about the letters becomes one
//! about numbers outside the zeros of finitely many known polynomials.

use std::cell::RefCell;
use std::collections::HashSet;
use std::rc::Rc;

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_polynomials::{Monomial, MonomialOrder, MultivariateIntegerPolynomial as Integral};

use super::budget::{of_gcd, of_product};
use super::{BaseField, Budget, Field, IntegerRelations, PrimeField};
use crate::constants;
use crate::error::{Error, Result};
use crate::polynomial::Polynomial;

const ORDER: MonomialOrder = MonomialOrder::Lexicographic;

/// Distinct polynomials kept by the record. Above that it is marked
/// incomplete.
const RECORDED: usize = 4_096;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParameterFraction {
    numerator: Integral,
    denominator: Integral,
}

impl ParameterFraction {
    pub fn numerator(&self) -> &Integral {
        &self.numerator
    }

    /// Its leading coefficient in the lexicographic order is positive.
    pub fn denominator(&self) -> &Integral {
        &self.denominator
    }

    /// The value at a point; `None` where the denominator vanishes.
    pub fn value_at(&self, point: &[Rational], run: &Run) -> Result<Option<Rational>> {
        let below = evaluate(&self.denominator, point, run)?;
        if below.is_zero() {
            return Ok(None);
        }
        Ok(Some(
            evaluate(&self.numerator, point, run)?.divide(&below, run)?,
        ))
    }
}

#[derive(Default)]
struct Record {
    nonzero: HashSet<Integral>,
    overflowed: bool,
}

#[derive(Clone)]
pub struct ParameterField<'r> {
    budget: Budget<'r>,
    letters: usize,
    record: Rc<RefCell<Record>>,
}

/// The value of a polynomial without letters.
fn constant(p: &Integral) -> Option<Integer> {
    match p.terms() {
        [] => Some(Integer::ZERO),
        [(monomial, value)] if monomial.total_degree() == 0 => Some(value.clone()),
        _ => None,
    }
}

/// The value of an integer polynomial at a rational point.
pub(crate) fn evaluate(p: &Integral, point: &[Rational], run: &Run) -> Result<Rational> {
    if p.variable_count() != point.len() {
        return Err(Error::InvalidInput("a point has too few coordinates"));
    }
    let mut sum = Rational::ZERO;
    for (monomial, c) in p.terms() {
        run.check()?;
        let mut term = Rational::from_integer(c.clone());
        for (value, &exponent) in point.iter().zip(monomial.exponents()) {
            if exponent > 0 {
                term = term.multiply(&value.power(i64::from(exponent), run)?, run)?;
            }
        }
        sum = sum.add(&term, run)?;
    }
    Ok(sum)
}

impl<'r> ParameterField<'r> {
    pub fn new(run: &'r Run, letters: usize) -> Self {
        Self::within(Budget::unlimited(run), letters)
    }

    pub fn within(budget: Budget<'r>, letters: usize) -> Self {
        ParameterField {
            budget,
            letters,
            record: Rc::default(),
        }
    }

    /// The budget, for as long as the caller holds it.
    pub(crate) fn shared_budget(&self) -> Budget<'r> {
        self.budget
    }

    pub fn letter_count(&self) -> usize {
        self.letters
    }

    fn product(&self, a: &Integral, b: &Integral) -> Result<Integral> {
        self.budget.spend(|| of_product(a, b))?;
        Ok(a.multiply(b, self.budget.run)?)
    }

    /// The gcd and both cofactors.
    fn common_divisor(&self, a: &Integral, b: &Integral) -> Result<(Integral, Integral, Integral)> {
        self.budget.spend(|| of_gcd(a, b))?;
        Ok(a.gcd(b, self.budget.run)?)
    }

    fn whole(&self, value: Integer) -> Integral {
        Integral::constant(self.letters, ORDER, value)
    }

    /// The letter with this index.
    pub fn letter(&self, index: usize) -> Result<ParameterFraction> {
        Ok(ParameterFraction {
            numerator: Integral::variable(self.letters, ORDER, index)
                .ok_or(Error::InvalidInput("there is no such letter"))?,
            denominator: self.whole(Integer::ONE),
        })
    }

    pub fn rational(&self, value: &Rational) -> ParameterFraction {
        ParameterFraction {
            numerator: self.whole(value.numerator().clone()),
            denominator: self.whole(value.denominator().clone()),
        }
    }

    /// `numerator / denominator`; [`Error::NotInvertible`] for a zero
    /// denominator.
    pub fn fraction(
        &self,
        numerator: &Integral,
        denominator: &Integral,
    ) -> Result<ParameterFraction> {
        if denominator.is_zero() {
            return Err(Error::NotInvertible);
        }
        if numerator.is_zero() {
            return Ok(self.zero());
        }
        if constant(denominator) == Some(Integer::ONE) {
            return Ok(ParameterFraction {
                numerator: numerator.clone(),
                denominator: denominator.clone(),
            });
        }
        let (_, mut above, mut below) = self.common_divisor(numerator, denominator)?;
        if below.leading_term().is_some_and(|(_, c)| c.is_negative()) {
            above = above.negate();
            below = below.negate();
        }
        Ok(ParameterFraction {
            numerator: above,
            denominator: below,
        })
    }

    /// The irreducible factors of the polynomials recorded so far, or
    /// `None` when there were too many to keep.
    pub fn recorded(&self) -> Result<Option<Vec<Integral>>> {
        let record = self.record.borrow();
        if record.overflowed {
            return Ok(None);
        }
        let mut polynomials: Vec<Integral> = record.nonzero.iter().cloned().collect();
        // An order that does not depend on the hashes.
        polynomials.sort_by_cached_key(|p| (p.total_degree(), format!("{p:?}")));
        self.irreducible_factors(&polynomials).map(Some)
    }

    /// The distinct irreducible factors of nonzero polynomials, in the
    /// order in which they are found.
    pub fn irreducible_factors(&self, polynomials: &[Integral]) -> Result<Vec<Integral>> {
        let mut factors: Vec<Integral> = Vec::new();
        for p in polynomials {
            // Known factors first: this is cheaper than factoring again.
            let mut rest = p.clone();
            for known in &factors {
                loop {
                    let (common, cofactor, _) = self.common_divisor(&rest, known)?;
                    if constant(&common).is_some() {
                        break;
                    }
                    rest = cofactor;
                }
            }
            if constant(&rest).is_some() {
                continue;
            }
            for (factor, _) in rest.factor(self.budget.run)?.factors {
                if constant(&factor).is_none() && !factors.contains(&factor) {
                    factors.push(factor);
                }
            }
        }
        Ok(factors)
    }

    /// Records the denominator of an element that was not computed here, so
    /// that the element has a value wherever no recorded polynomial
    /// vanishes.
    pub(crate) fn record_input(&self, a: &ParameterFraction) {
        self.remember(&a.denominator);
    }

    fn remember(&self, p: &Integral) {
        if constant(p).is_some() {
            return;
        }
        let mut record = self.record.borrow_mut();
        if record.nonzero.contains(p) {
            return;
        }
        if record.nonzero.len() >= RECORDED {
            record.overflowed = true;
            return;
        }
        record.nonzero.insert(p.clone());
    }
}

impl Field for ParameterField<'_> {
    type Element = ParameterFraction;

    fn budget(&self) -> Budget<'_> {
        self.budget
    }

    fn zero(&self) -> ParameterFraction {
        self.rational(&Rational::ZERO)
    }

    fn one(&self) -> ParameterFraction {
        self.rational(&Rational::ONE)
    }

    fn integer(&self, value: i64) -> Result<ParameterFraction> {
        Ok(self.rational(&Rational::from_integer(Integer::from_i64(value))))
    }

    fn is_zero(&self, a: &ParameterFraction) -> bool {
        self.remember(&a.numerator);
        a.numerator.is_zero()
    }

    fn add(&self, a: &ParameterFraction, b: &ParameterFraction) -> Result<ParameterFraction> {
        if a.denominator == b.denominator {
            return self.fraction(&a.numerator.add(&b.numerator)?, &a.denominator);
        }
        let above = self
            .product(&a.numerator, &b.denominator)?
            .add(&self.product(&b.numerator, &a.denominator)?)?;
        self.fraction(&above, &self.product(&a.denominator, &b.denominator)?)
    }

    fn subtract(&self, a: &ParameterFraction, b: &ParameterFraction) -> Result<ParameterFraction> {
        self.add(a, &self.negate(b)?)
    }

    fn multiply(&self, a: &ParameterFraction, b: &ParameterFraction) -> Result<ParameterFraction> {
        self.fraction(
            &self.product(&a.numerator, &b.numerator)?,
            &self.product(&a.denominator, &b.denominator)?,
        )
    }

    fn negate(&self, a: &ParameterFraction) -> Result<ParameterFraction> {
        Ok(ParameterFraction {
            numerator: a.numerator.negate(),
            denominator: a.denominator.clone(),
        })
    }

    fn inverse(&self, a: &ParameterFraction) -> Result<ParameterFraction> {
        self.remember(&a.numerator);
        self.fraction(&a.denominator, &a.numerator)
    }
}

impl BaseField for ParameterField<'_> {
    /// By factoring over ℤ in the letters and the polynomial's own
    /// variable, which comes first (Gauss' lemma).
    fn factor(
        &self,
        p: &Polynomial<ParameterFraction>,
    ) -> Result<Vec<Polynomial<ParameterFraction>>> {
        if p.is_zero() {
            return Err(Error::InvalidInput("zero has no factorization"));
        }
        let mut common = self.whole(Integer::ONE);
        for c in p.coefficients() {
            let (_, missing, _) = self.common_divisor(&c.denominator, &common)?;
            common = self.product(&common, &missing)?;
        }
        let mut terms = Vec::new();
        for (power, c) in p.coefficients().iter().enumerate() {
            let power = u32::try_from(power).map_err(|_| Error::Internal("a degree overflowed"))?;
            let (_, scale, _) = self.common_divisor(&common, &c.denominator)?;
            for (monomial, value) in self.product(&c.numerator, &scale)?.terms() {
                let mut exponents = Vec::with_capacity(self.letters + 1);
                exponents.push(power);
                exponents.extend_from_slice(monomial.exponents());
                terms.push((Monomial::new(exponents), value.clone()));
            }
        }
        let whole = Integral::new(self.letters + 1, ORDER, terms)?;
        self.budget.spend(|| {
            of_gcd(&whole, &whole).saturating_mul(u64::from(whole.total_degree().unwrap_or(0)))
        })?;
        let mut factors = Vec::new();
        for (factor, _) in whole.factor(self.budget.run)?.factors {
            let mut by_power: Vec<Vec<(Monomial, Integer)>> = Vec::new();
            for (monomial, value) in factor.terms() {
                let (power, letters) = monomial
                    .exponents()
                    .split_first()
                    .ok_or(Error::Internal("a monomial has no variables"))?;
                let power = *power as usize;
                if by_power.len() <= power {
                    by_power.resize(power + 1, Vec::new());
                }
                by_power[power].push((Monomial::from_slice(letters), value.clone()));
            }
            if by_power.len() <= 1 {
                continue;
            }
            let mut coefficients = Vec::with_capacity(by_power.len());
            for terms in by_power {
                coefficients.push(ParameterFraction {
                    numerator: Integral::new(self.letters, ORDER, terms)?,
                    denominator: self.whole(Integer::ONE),
                });
            }
            factors.push(crate::polynomial::monic(
                self,
                &Polynomial::new(self, coefficients),
            )?);
        }
        Ok(factors)
    }

    /// The elements, multiplied by a common denominator, are vectors over ℚ
    /// of their coefficients. The letters are independent, so this loses no
    /// relation and adds none.
    fn integer_relations(
        &self,
        vectors: &[Vec<ParameterFraction>],
    ) -> Result<IntegerRelations<ParameterFraction>> {
        let length = vectors.first().map_or(0, Vec::len);
        let mut common = self.whole(Integer::ONE);
        for entry in vectors.iter().flatten() {
            let (_, missing, _) = self.common_divisor(&entry.denominator, &common)?;
            common = self.product(&common, &missing)?;
        }
        let mut places: Vec<(usize, Monomial)> = Vec::new();
        let mut flat = Vec::with_capacity(vectors.len());
        for vector in vectors {
            let mut row: Vec<Rational> = vec![Rational::ZERO; places.len()];
            for (position, entry) in vector.iter().enumerate() {
                let (_, scale, _) = self.common_divisor(&common, &entry.denominator)?;
                for (monomial, value) in self.product(&entry.numerator, &scale)?.terms() {
                    let index = places
                        .iter()
                        .position(|(at, known)| *at == position && known == monomial)
                        .unwrap_or_else(|| {
                            places.push((position, monomial.clone()));
                            places.len() - 1
                        });
                    if row.len() <= index {
                        row.resize(index + 1, Rational::ZERO);
                    }
                    row[index] = Rational::from_integer(value.clone());
                }
            }
            flat.push(row);
        }
        for row in &mut flat {
            row.resize(places.len(), Rational::ZERO);
        }
        let found = constants::integer_relations(&flat, self.budget.run)?;
        let scale = self.fraction(&self.whole(Integer::ONE), &common)?;
        let mut basis = Vec::with_capacity(found.basis.len());
        for row in &found.basis {
            let mut vector = vec![self.zero(); length];
            for ((position, monomial), value) in places.iter().zip(row) {
                if value.is_zero() {
                    continue;
                }
                let term = self.fraction(
                    &Integral::new(
                        self.letters,
                        ORDER,
                        vec![(monomial.clone(), value.numerator().clone())],
                    )?,
                    &self.whole(value.denominator().clone()),
                )?;
                vector[*position] = self.add(&vector[*position], &term)?;
            }
            for entry in &mut vector {
                *entry = self.multiply(entry, &scale)?;
            }
            basis.push(vector);
        }
        Ok(IntegerRelations {
            basis,
            multiplicities: found.multiplicities,
        })
    }

    fn as_rational(&self, a: &ParameterFraction) -> Option<Rational> {
        let above = constant(&a.numerator)?;
        // Integers, and the denominator is not zero.
        Rational::new(above, constant(&a.denominator)?, self.budget.run).ok()
    }

    fn letters(&self) -> usize {
        self.letters
    }

    fn image(
        &self,
        a: &ParameterFraction,
        field: &PrimeField<'_>,
        values: &[u64],
    ) -> Result<Option<u64>> {
        let below = image_of(&a.denominator, field, values)?;
        if below == 0 {
            return Ok(None);
        }
        let above = image_of(&a.numerator, field, values)?;
        Ok(Some(field.divide(&above, &below)?))
    }

    fn reconstruct(
        &self,
        _residue: &Integer,
        _modulus: &Integer,
    ) -> Result<Option<ParameterFraction>> {
        Ok(None)
    }
}

fn image_of(p: &Integral, field: &PrimeField<'_>, values: &[u64]) -> Result<u64> {
    let mut sum = 0;
    for (monomial, c) in p.terms() {
        let mut term = field.reduce_integer(c)?;
        for (value, &exponent) in values.iter().zip(monomial.exponents()) {
            term = field.multiply(&term, &field.power(*value, u64::from(exponent)))?;
        }
        sum = field.add(&sum, &term)?;
    }
    Ok(sum)
}
