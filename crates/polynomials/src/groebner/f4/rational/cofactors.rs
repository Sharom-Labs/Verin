//! Expressions of a proved basis in the generators, by a second replay of the
//! trace.
//!
//! Each step of the trace is a linear system: for the rows `r_i` that gave
//! the new polynomials `h_j`, and the reducers `u_k`,
//!
//! `r_i = Σ x_ik u_k + Σ y_ij h_j`.
//!
//! The rows and the reducers are monomials times generators or earlier
//! polynomials, whose cofactors are known, and the matrix of the `y_ij` is
//! invertible. So its inverse gives the cofactors of the `h_j`. This is done
//! modulo primes, without any proof, and the cofactors are lifted as the
//! basis was. At the end the products are multiplied out over the rationals
//! and compared with the basis: this identity is all that a certificate
//! needs, and it does not depend on how the cofactors were found.
//!
//! The homogeneous computation bounds the degrees: the cofactor of a
//! generator of degree `d` in an element that was found in degree `e` has at
//! most the degree `e - d`.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

use verin_arithmetic::Integer;
use verin_number_theory::Modulus;

use super::super::super::convert;
use super::super::super::sparse::Sparse;
use super::super::engine::Step;
use super::super::field::{Field, Lanes};
use super::super::monomials::{Layout, Table};
use super::super::pace::{Pace, Stop};
use super::lift::{Further, lifted};
use super::primes::{LANES, Primes, work_of_residues};
use super::trace::{Trace, monic, replay};
use crate::{Monomial, MonomialOrder, MultivariateIntegerPolynomial, PolynomialError};

/// The most terms of cofactors to keep at once, with those of the rows of the
/// step at hand: about 1 GiB with their monomials.
const MOST_TERMS: usize = 1 << 23;

/// Work for a term of a product, which goes through two hash tables.
const WORK_PER_TERM: u64 = 8;

/// A number modulo each prime of a batch.
type Residues = [u32; LANES];

const ZERO: Residues = [0; LANES];

/// A linear combination of monomials times generators: the number of the
/// generator in the engine's order, the monomial, and the coefficient.
type Combination = Vec<Part>;
type Part = (u32, u32, Residues);

/// A combination that terms are added to, by [`key`].
type Sum = HashMap<u64, Residues, BuildHasherDefault<Mixed>>;

fn key(generator: u32, monomial: u32) -> u64 {
    u64::from(generator) << 32 | u64::from(monomial)
}

/// A hash for keys that nobody chooses to collide: numbers given here.
#[derive(Default)]
struct Mixed(u64);

impl Hasher for Mixed {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.write_u64(u64::from(byte));
        }
    }

    fn write_u64(&mut self, value: u64) {
        let product = (self.0 ^ value).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        // The table takes its bits from both ends.
        self.0 = product ^ (product >> 32);
    }
}

/// The cofactor of one generator.
pub(in crate::groebner) struct Cofactor {
    pub(in crate::groebner) generator: usize,
    /// Positive or negative, not 0.
    pub(in crate::groebner) denominator: Integer,
    pub(in crate::groebner) numerator: Sparse<Integer>,
}

/// For each element of the basis the cofactors that are not zero. They give
/// the monic multiples of the elements.
pub(in crate::groebner) type Cofactors = Vec<Vec<Cofactor>>;

/// The cofactors of the polynomials that `trace.result` names. The order of
/// their terms is that of `plain`. `None` when there are too many, or when a
/// prime gives something wrong.
pub(super) fn cofactors(
    trace: &Trace,
    plain: &Layout,
    generators: &[Vec<Integer>],
    primes: &mut Primes<'_>,
    pace: &Pace<'_>,
) -> Result<Option<Cofactors>, Stop> {
    let Some(batch) = primes.batch(pace)? else {
        return Ok(None);
    };
    let Some(first) = image(trace, plain, generators, batch, pace)? else {
        return Ok(None);
    };
    // One group with its own denominator for each cofactor.
    let groups: Vec<(usize, &[Part])> = first
        .elements
        .iter()
        .enumerate()
        .flat_map(|(element, terms)| {
            let groups = terms.chunk_by(|a, b| a.0 == b.0);
            groups.map(move |group| (element, group))
        })
        .collect();
    let sizes: Vec<usize> = groups.iter().map(|(_, group)| group.len()).collect();
    let mut waiting = Some((batch, first.values()));
    let further = || -> Result<Further, Stop> {
        let (batch, values) = match waiting.take() {
            Some(known) => known,
            None => {
                let Some(batch) = primes.batch(pace)? else {
                    return Ok(Further::Exhausted);
                };
                let image = image(trace, plain, generators, batch, pace)?;
                let Some(image) = image.filter(|image| image.has_places_of(&first, plain)) else {
                    return Ok(Further::Misfit);
                };
                (batch, image.values())
            }
        };
        let images = batch.into_iter().enumerate();
        let images = images.map(|(lane, prime)| {
            let values = values.iter().map(|value| value[lane]);
            (prime, values.collect())
        });
        Ok(Further::Images(images.collect()))
    };
    let Some((lifted, _)) = lifted(&sizes, further, pace)? else {
        return Ok(None);
    };
    let mut result: Cofactors = trace.result.iter().map(|_| Vec::new()).collect();
    for ((element, group), numbers) in groups.into_iter().zip(lifted) {
        let mut numbers = numbers.into_iter();
        let Some(denominator) = numbers.next() else {
            return Ok(None);
        };
        let places = group.iter().map(|term| term.1);
        let mut terms: Vec<(u32, Integer)> = places.zip(numbers).collect();
        terms.retain(|(_, value)| !value.is_zero());
        if terms.is_empty() {
            continue;
        }
        terms.sort_by(|a, b| first.table.compare(plain, b.0, a.0));
        let mut numerator = Sparse::with_capacity(plain.variables + 1, terms.len());
        for (monomial, value) in terms {
            let row = plain.unpack(first.table.words(plain, monomial))?;
            numerator.push(&row, value);
        }
        result[element].push(Cofactor {
            generator: trace.engine.origins[group[0].0 as usize],
            denominator,
            numerator,
        });
    }
    Ok(Some(result))
}

/// Whether `Σ cofactor * generator` is the monic multiple of each element:
/// multiplied out with integers, after clearing the denominators.
pub(super) fn multiply_back(
    basis: &[Sparse<Integer>],
    cofactors: &Cofactors,
    generators: &[Sparse<Integer>],
    order: MonomialOrder,
    pace: &Pace<'_>,
) -> Result<bool, Stop> {
    let run = pace.run();
    let Some(width) = generators.first().map(|generator| generator.width) else {
        return Ok(basis.is_empty());
    };
    let generators: Vec<MultivariateIntegerPolynomial> = generators
        .iter()
        .map(|generator| convert::to_integer(generator, order))
        .collect();
    let one = Monomial::one(width - 1);
    for (element, parts) in basis.iter().zip(cofactors) {
        let mut common = Integer::ONE;
        for part in parts {
            let shared = common.gcd(&part.denominator, run)?;
            let (rest, _) = part.denominator.divide_floor(&shared, run)?;
            common.multiply_assign(&rest, run)?;
        }
        let mut sum = MultivariateIntegerPolynomial::zero(width - 1, order);
        for part in parts {
            let (scale, rest) = common.divide_floor(&part.denominator, run)?;
            if !rest.is_zero() {
                return Ok(false);
            }
            let scale = scale.multiply(&element.coefficients[0], run)?;
            let generator = &generators[part.generator];
            let terms = part.numerator.len() as u64 * generator.terms().len() as u64;
            pace.charge(WORK_PER_TERM * terms)?;
            let product = convert::to_integer(&part.numerator, order).multiply(generator, run);
            let product = match product {
                Ok(product) => product.multiply_by_term(&one, &scale, run)?,
                Err(PolynomialError::ExponentOverflow) => return Ok(false),
                Err(error) => return Err(error.into()),
            };
            sum = sum.add(&product)?;
        }
        let multiple = convert::to_integer(element, order).multiply_by_term(&one, &common, run)?;
        if common.is_zero() || sum != multiple {
            return Ok(false);
        }
    }
    Ok(basis.len() == cofactors.len())
}

/// The combinations of all polynomials so far, with monomials of one layout.
struct Expressions<'a> {
    layout: &'a Layout,
    table: Table,
    /// The packed leading monomials of the polynomials.
    leads: Vec<Vec<u64>>,
    combinations: Vec<Combination>,
    terms: usize,
}

/// The cofactors of the result modulo a batch of primes.
struct Image {
    table: Table,
    /// Sorted by the generator and the number of the monomial.
    elements: Vec<Combination>,
}

impl Image {
    fn values(&self) -> Vec<Residues> {
        self.elements.iter().flatten().map(|term| term.2).collect()
    }

    /// Whether the terms are in the places of another image, in the same
    /// order. Monomials are numbered as they turn up, so this can only fail
    /// if a coefficient vanishes modulo all primes of a batch.
    fn has_places_of(&self, other: &Image, layout: &Layout) -> bool {
        self.elements.len() == other.elements.len()
            && self.elements.iter().zip(&other.elements).all(|(a, b)| {
                a.len() == b.len()
                    && a.iter().zip(b).all(|(a, b)| {
                        a.0 == b.0
                            && self.table.words(layout, a.1) == other.table.words(layout, b.1)
                    })
            })
    }
}

/// `None` when the trace does not fit one of the primes or there are too many
/// terms.
fn image(
    trace: &Trace,
    plain: &Layout,
    generators: &[Vec<Integer>],
    primes: [Modulus; LANES],
    pace: &Pace<'_>,
) -> Result<Option<Image>, Stop> {
    let field = Lanes::new(primes);
    let (engine, layout) = (&trace.engine, &trace.engine.layout);
    let mut polynomials = Vec::with_capacity(generators.len());
    let mut expressions = Expressions {
        layout,
        table: Table::new(),
        leads: engine.leads.iter().map(|lead| lead.words.clone()).collect(),
        combinations: Vec::new(),
        terms: 0,
    };
    let one = expressions.table.insert(layout, &vec![0; layout.words]);
    for (number, generator) in generators.iter().enumerate() {
        pace.charge(LANES as u64 * work_of_residues(generator))?;
        // The engine's polynomials are monic.
        let Some((lead, polynomial)) = monic(field, generator, primes) else {
            return Ok(None);
        };
        let Some(scale) = invertible(field, lead) else {
            return Ok(None);
        };
        polynomials.push(polynomial);
        let own = vec![(number as u32, one, scale)];
        expressions.combinations.push(own);
    }
    if !replay(field, &trace.steps, &mut polynomials, pace)? {
        return Ok(None);
    }
    let (homogeneous, last) = trace.steps.split_at(trace.homogeneous);
    for step in homogeneous {
        if !expressions.add(field, step, &polynomials, pace)? {
            return Ok(None);
        }
    }
    let mut expressions = expressions.without_last_variable(plain)?;
    for step in last {
        if !expressions.add(field, step, &polynomials, pace)? {
            return Ok(None);
        }
    }
    let results = trace.result.iter();
    let elements = results.map(|(number, _)| expressions.combinations[*number].clone());
    Ok(Some(Image {
        elements: elements.collect(),
        table: expressions.table,
    }))
}

/// The inverse, `None` if one of the residues has none.
fn invertible(field: Lanes<LANES>, value: Residues) -> Option<Residues> {
    let inverse = field.inverse(value)?;
    field
        .is_one(field.multiply(value, inverse))
        .then_some(inverse)
}

impl Expressions<'_> {
    /// The combinations of the polynomials that a step gave. Whether there
    /// was room for them and the step was a right one.
    fn add(
        &mut self,
        field: Lanes<LANES>,
        step: &Step,
        polynomials: &[Vec<Residues>],
        pace: &Pace<'_>,
    ) -> Result<bool, Stop> {
        let size = step.columns.len();
        let basis = &polynomials[step.first..][..size];
        // The matrix of the `y` with the unit matrix, and the rest of each
        // row: `r_i - Σ x_ik u_k`.
        let mut matrix = Vec::with_capacity(size);
        let mut rests: Vec<Sum> = Vec::with_capacity(size);
        // All rows of the step are held at once, so they count together.
        let mut held = self.terms;
        for (index, &row) in step.useful.iter().enumerate() {
            let factors =
                step.matrix
                    .combination(field, polynomials, row, &step.columns, basis, pace)?;
            let Some(factors) = factors else {
                return Ok(false);
            };
            let (reducers, own) = factors.split_at(step.matrix.reducers());
            let mut rest = Sum::default();
            let lead = step.matrix.leading(row);
            self.subtract(
                field,
                &mut rest,
                step,
                lead,
                row,
                field.negate(field.element(1)),
                pace,
            )?;
            for (column, &factor) in reducers.iter().enumerate() {
                if factor != ZERO {
                    let row = step.matrix.reducing_row(column);
                    self.subtract(field, &mut rest, step, column as u32, row, factor, pace)?;
                    if held + rest.len() > MOST_TERMS {
                        return Ok(false);
                    }
                }
            }
            held += rest.len();
            if held > MOST_TERMS {
                return Ok(false);
            }
            rests.push(rest);
            let mut entries = own.to_vec();
            entries.resize(2 * size, ZERO);
            entries[size + index] = field.element(1);
            matrix.push(entries);
        }
        if matrix.len() != size || !invert(field, &mut matrix, pace)? {
            return Ok(false);
        }
        for (entries, columns) in matrix.iter().zip(&step.columns) {
            let mut sum = Sum::default();
            for (&factor, rest) in entries[size..].iter().zip(&rests) {
                if factor == ZERO {
                    continue;
                }
                pace.charge(WORK_PER_TERM * rest.len() as u64)?;
                let negative = field.negate(factor);
                for (&key, &value) in rest {
                    subtract(field, sum.entry(key).or_insert(ZERO), negative, value);
                }
            }
            let terms = sum.into_iter().filter(|(_, value)| *value != ZERO);
            let mut combination: Combination = terms
                .map(|(key, value)| ((key >> 32) as u32, key as u32, value))
                .collect();
            // The same order on every run.
            combination.sort_unstable();
            self.terms += combination.len();
            if self.terms > MOST_TERMS {
                return Ok(false);
            }
            self.combinations.push(combination);
            // Known for the homogeneous steps already.
            if self.leads.len() < self.combinations.len() {
                let words = step.matrix.monomial(self.layout, columns[0]);
                self.leads.push(words.to_vec());
            }
        }
        Ok(true)
    }

    /// Subtract `factor` times the combination of a row of the matrix, which
    /// has the leading column `lead`.
    #[allow(clippy::too_many_arguments)]
    fn subtract(
        &mut self,
        field: Lanes<LANES>,
        sum: &mut Sum,
        step: &Step,
        lead: u32,
        row: u32,
        factor: Residues,
        pace: &Pace<'_>,
    ) -> Result<(), Stop> {
        let polynomial = step.matrix.polynomial(row);
        let words = step.matrix.monomial(self.layout, lead);
        let shift: Vec<u64> = words
            .iter()
            .zip(&self.leads[polynomial])
            .map(|(a, b)| a - b)
            .collect();
        let combination = &self.combinations[polynomial];
        pace.charge(WORK_PER_TERM * (1 + combination.len() as u64))?;
        let mut product = Vec::with_capacity(shift.len());
        for &(generator, monomial, value) in combination {
            product.clear();
            let own = self.table.words(self.layout, monomial);
            self.layout.product(own, &shift, &mut product)?;
            let key = key(generator, self.table.insert(self.layout, &product));
            subtract(field, sum.entry(key).or_insert(ZERO), factor, value);
        }
        Ok(())
    }

    /// The same without the last variable. In each cofactor it only filled up
    /// the degree, so no two terms fall together.
    fn without_last_variable<'b>(&self, plain: &'b Layout) -> Result<Expressions<'b>, Stop> {
        let shorter = |words: &[u64]| -> Result<Vec<u64>, Stop> {
            let mut row = self.layout.unpack(words)?;
            let last = row.pop().unwrap_or(0);
            row[0] -= last;
            let mut words = Vec::new();
            plain.pack(&row, &mut words)?;
            Ok(words)
        };
        let mut table = Table::new();
        let mut numbers = Vec::with_capacity(self.table.len());
        for number in 0..self.table.len() as u32 {
            let words = shorter(self.table.words(self.layout, number))?;
            numbers.push(table.insert(plain, &words));
        }
        let mut leads = Vec::with_capacity(self.combinations.len());
        for lead in &self.leads[..self.combinations.len()] {
            leads.push(shorter(lead)?);
        }
        let combinations = self.combinations.iter().map(|combination| {
            let terms = combination.iter();
            terms
                .map(|&(generator, monomial, value)| (generator, numbers[monomial as usize], value))
                .collect()
        });
        Ok(Expressions {
            layout: plain,
            table,
            leads,
            combinations: combinations.collect(),
            terms: self.terms,
        })
    }
}

/// `slot -= factor * value`.
fn subtract(field: Lanes<LANES>, slot: &mut Residues, factor: Residues, value: Residues) {
    let difference = field.subtract_product(field.load(*slot), factor, value);
    *slot = field.reduce(difference).unwrap_or(ZERO);
}

/// Reduce the left half of a matrix to the unit matrix. Whether that is
/// possible modulo each prime with the same pivots.
fn invert(field: Lanes<LANES>, rows: &mut [Vec<Residues>], pace: &Pace<'_>) -> Result<bool, Stop> {
    for column in 0..rows.len() {
        let found =
            (column..rows.len()).find_map(|row| Some((row, invertible(field, rows[row][column])?)));
        let Some((found, scale)) = found else {
            return Ok(false);
        };
        rows.swap(found, column);
        let pivot: Vec<Residues> = rows[column]
            .iter()
            .map(|&entry| field.multiply(entry, scale))
            .collect();
        for (index, row) in rows.iter_mut().enumerate() {
            let factor = row[column];
            if index != column && factor != ZERO {
                pace.charge(4 * pivot.len() as u64)?;
                for (slot, &entry) in row.iter_mut().zip(&pivot) {
                    subtract(field, slot, factor, entry);
                }
            }
        }
        rows[column] = pivot;
    }
    Ok(true)
}
