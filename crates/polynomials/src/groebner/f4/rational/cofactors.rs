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

use std::collections::{BTreeMap, HashMap};

use verin_arithmetic::{Integer, Rational};
use verin_number_theory::Modulus;

use super::super::super::sparse::Sparse;
use super::super::engine::Step;
use super::super::field::{Field, HalfWord};
use super::super::monomials::{Layout, Table};
use super::super::pace::{Pace, Stop};
use super::lift::{Further, lifted};
use super::primes::{Primes, residue, work_of_residues};
use super::trace::{Trace, replay};

/// The most terms of cofactors to keep for one prime, with those of the rows of
/// the step at hand: about 1 GiB with their monomials.
const MOST_TERMS: usize = 1 << 23;

/// Work for a term of a product, which goes through two hash tables.
const WORK_PER_TERM: u64 = 32;

/// A linear combination of monomials times generators: the number of the
/// generator in the engine's order, the monomial, and the coefficient.
type Combination = Vec<(u32, u32, u32)>;

/// The place of a coefficient in the result: the element of the basis, the
/// generator as it was given, and the exponents of the monomial.
type Place = (usize, usize, Vec<u32>);

/// For each element of the basis the cofactor of each generator that is not
/// zero, by the number of the generator. The elements are monic.
pub(super) type Cofactors = Vec<Vec<(usize, Sparse<Rational>)>>;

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
    let Some(prime) = primes.next(pace)? else {
        return Ok(None);
    };
    let Some(first) = image(trace, plain, generators, prime, pace)? else {
        return Ok(None);
    };
    // One group with its own denominator for each cofactor.
    let places: Vec<&Place> = first.keys().collect();
    let groups: Vec<&[&Place]> = places.chunk_by(|a, b| (a.0, a.1) == (b.0, b.1)).collect();
    let sizes: Vec<usize> = groups.iter().map(|group| group.len()).collect();
    let further = || -> Result<Further, Stop> {
        let Some(prime) = primes.next(pace)? else {
            return Ok(Further::Exhausted);
        };
        let Some(image) = image(trace, plain, generators, prime, pace)? else {
            return Ok(Further::Misfit);
        };
        let values: Vec<u32> = places
            .iter()
            .map(|place| image.get(*place).copied().unwrap_or(0))
            .collect();
        // Nothing may turn up in another place.
        if values.iter().filter(|value| **value != 0).count() != image.len() {
            return Ok(Further::Misfit);
        }
        Ok(Further::Images(vec![(prime, values)]))
    };
    let Some((lifted, _)) = lifted(&sizes, further, pace)? else {
        return Ok(None);
    };
    let mut result: Cofactors = vec![Vec::new(); trace.result.len()];
    for (group, numbers) in groups.iter().zip(&lifted) {
        let Some((denominator, numerators)) = numbers.split_first() else {
            return Ok(None);
        };
        let mut terms = Vec::with_capacity(group.len());
        for (place, numerator) in group.iter().zip(numerators) {
            if numerator.is_zero() {
                continue;
            }
            let value = Rational::new(numerator.clone(), denominator.clone(), pace.run())?;
            let mut words = Vec::new();
            plain.pack(&place.2, &mut words)?;
            terms.push((words, &place.2, value));
        }
        terms.sort_by(|a, b| {
            let degree = |row: &[u32]| u64::from(row[0]);
            plain.compare((degree(b.1), &b.0[..]), (degree(a.1), &a.0[..]))
        });
        let mut cofactor = Sparse::with_capacity(plain.variables + 1, terms.len());
        for (_, row, value) in terms {
            cofactor.push(row, value);
        }
        let &(element, generator, _) = group[0];
        if !cofactor.is_zero() {
            result[element].push((generator, cofactor));
        }
    }
    Ok(Some(result))
}

/// Whether `Σ cofactor * generator` is the monic multiple of each element.
pub(super) fn multiply_back(
    basis: &[Sparse<Integer>],
    cofactors: &Cofactors,
    generators: &[Sparse<Integer>],
    pace: &Pace<'_>,
) -> Result<bool, Stop> {
    let run = pace.run();
    for (element, parts) in basis.iter().zip(cofactors) {
        let mut sum: HashMap<Vec<u32>, Rational> = HashMap::new();
        for (number, cofactor) in parts {
            let generator = &generators[*number];
            for index in 0..cofactor.len() {
                pace.charge(WORK_PER_TERM * 8 * generator.len() as u64)?;
                for other in 0..generator.len() {
                    let rows = cofactor.row(index).iter().zip(generator.row(other));
                    let row: Option<Vec<u32>> = rows.map(|(a, b)| a.checked_add(*b)).collect();
                    let Some(row) = row else {
                        return Ok(false);
                    };
                    let value = Rational::from_integer(generator.coefficients[other].clone())
                        .multiply(&cofactor.coefficients[index], run)?;
                    let slot = sum.entry(row).or_insert(Rational::ZERO);
                    *slot = slot.add(&value, run)?;
                }
            }
        }
        let lead = Rational::from_integer(element.coefficients[0].clone());
        for index in 0..element.len() {
            let value = Rational::from_integer(element.coefficients[index].clone());
            let value = value.divide(&lead, run)?;
            if sum.remove(element.row(index)) != Some(value) {
                return Ok(false);
            }
        }
        if !sum.values().all(Rational::is_zero) {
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

/// The cofactors modulo a prime, those that are not zero. `None` when the
/// trace does not fit it or there are too many terms.
fn image(
    trace: &Trace,
    plain: &Layout,
    generators: &[Vec<Integer>],
    prime: Modulus,
    pace: &Pace<'_>,
) -> Result<Option<BTreeMap<Place, u32>>, Stop> {
    let field = HalfWord::new(prime);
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
        pace.charge(work_of_residues(generator))?;
        let residues = generator.iter().map(|c| residue(c, prime));
        let residues: Vec<u32> = residues.collect();
        let Some(scale) = field.inverse(residues[0]) else {
            return Ok(None);
        };
        // The engine's polynomials are monic.
        polynomials.push(residues.iter().map(|&c| field.multiply(c, scale)).collect());
        expressions
            .combinations
            .push(vec![(number as u32, one, scale)]);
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
    // The cofactors of the result only; its last step, if there is one, needs
    // all of them.
    let mut expressions = expressions.without_last_variable(plain)?;
    for step in last {
        if !expressions.add(field, step, &polynomials, pace)? {
            return Ok(None);
        }
    }
    let mut result = BTreeMap::new();
    for (element, (number, _)) in trace.result.iter().enumerate() {
        for &(generator, monomial, value) in &expressions.combinations[*number] {
            let row = plain.unpack(expressions.table.words(plain, monomial))?;
            let origin = engine.origins[generator as usize];
            result.insert((element, origin, row), value);
        }
    }
    Ok(Some(result))
}

impl Expressions<'_> {
    /// The combinations of the polynomials that a step gave. Whether there
    /// was room for them and the step was a right one.
    fn add(
        &mut self,
        field: HalfWord,
        step: &Step,
        polynomials: &[Vec<u32>],
        pace: &Pace<'_>,
    ) -> Result<bool, Stop> {
        let size = step.columns.len();
        let basis = &polynomials[step.first..][..size];
        // The matrix of the `y` with the unit matrix, and the rest of each
        // row: `r_i - Σ x_ik u_k`.
        let mut matrix = Vec::with_capacity(size);
        let mut rests: Vec<HashMap<(u32, u32), u32>> = Vec::with_capacity(size);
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
            let mut rest = HashMap::new();
            let lead = step.matrix.leading(row);
            self.subtract(field, &mut rest, step, lead, row, field.negate(1), pace)?;
            for (column, &factor) in reducers.iter().enumerate() {
                if factor != 0 {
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
            entries.resize(2 * size, 0);
            entries[size + index] = 1;
            matrix.push(entries);
        }
        if matrix.len() != size || !invert(field, &mut matrix, pace)? {
            return Ok(false);
        }
        for (entries, columns) in matrix.iter().zip(&step.columns) {
            let mut sum: HashMap<(u32, u32), u32> = HashMap::new();
            for (&factor, rest) in entries[size..].iter().zip(&rests) {
                if factor == 0 {
                    continue;
                }
                pace.charge(WORK_PER_TERM * rest.len() as u64)?;
                let negative = field.negate(factor);
                for (&key, &value) in rest {
                    subtract(field, sum.entry(key).or_insert(0), negative, value);
                }
            }
            let terms = sum.into_iter().filter(|(_, value)| *value != 0);
            let mut combination: Combination = terms
                .map(|((generator, monomial), value)| (generator, monomial, value))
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
        field: HalfWord,
        sum: &mut HashMap<(u32, u32), u32>,
        step: &Step,
        lead: u32,
        row: u32,
        factor: u32,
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
            let key = (generator, self.table.insert(self.layout, &product));
            subtract(field, sum.entry(key).or_insert(0), factor, value);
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
fn subtract(field: HalfWord, slot: &mut u32, factor: u32, value: u32) {
    let difference = field.subtract_product(field.load(*slot), factor, value);
    *slot = field.reduce(difference).unwrap_or(0);
}

/// Reduce the left half of a matrix to the unit matrix. Whether that is
/// possible.
fn invert(field: HalfWord, rows: &mut [Vec<u32>], pace: &Pace<'_>) -> Result<bool, Stop> {
    for column in 0..rows.len() {
        let Some(found) = (column..rows.len()).find(|&row| rows[row][column] != 0) else {
            return Ok(false);
        };
        rows.swap(found, column);
        let Some(scale) = field.inverse(rows[column][column]) else {
            return Ok(false);
        };
        let pivot: Vec<u32> = rows[column]
            .iter()
            .map(|&entry| field.multiply(entry, scale))
            .collect();
        for (index, row) in rows.iter_mut().enumerate() {
            let factor = row[column];
            if index != column && factor != 0 {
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
