//! The steps of the first prime, repeated for further ones without the pairs
//! that gave nothing (Traverso, "Gröbner trace algorithms", ISSAC 1988).

use std::collections::HashSet;

use verin_arithmetic::Integer;
use verin_number_theory::Modulus;

use super::super::super::sparse::Sparse;
use super::super::engine::{Engine, Step, learn};
use super::super::field::{Field, HalfWord, Lanes};
use super::super::hilbert::Hilbert;
use super::super::mapped;
use super::super::monomials::Layout;
use super::super::pace::{Pace, Stop};
use super::primes::{LANES, residue, work_of_residues};

/// What stays the same for each prime.
pub(super) struct Trace {
    pub(super) engine: Engine<HalfWord>,
    /// The steps to the homogeneous basis, and then the one to the reduced
    /// basis of the ideal, if that is not a part of the first.
    pub(super) steps: Vec<Step>,
    /// The number of steps to the homogeneous basis.
    pub(super) homogeneous: usize,
    /// The reduced basis by decreasing leading monomial: the number of each
    /// polynomial and its rows of exponents, one after the other.
    pub(super) result: Vec<(usize, Vec<u32>)>,
}

/// Several primes' coefficients of some polynomials.
pub(super) type Image = Vec<Vec<[u32; LANES]>>;

impl Trace {
    /// `layout` is that of the homogeneous `generators`, and `plain` the one
    /// without the last variable. `None` if a constant turned up, or if the
    /// ideal modulo the prime has another Hilbert function than the given one.
    pub(super) fn new(
        layout: &Layout,
        plain: &Layout,
        generators: &[Sparse<Integer>],
        prime: Modulus,
        hilbert: Option<&Hilbert>,
        pace: &Pace<'_>,
    ) -> Result<Option<Trace>, Stop> {
        // The prime divides no coefficient, so no term is lost.
        let image: Vec<Sparse<u32>> = generators
            .iter()
            .map(|generator| mapped(generator, |c| residue(c, prime)))
            .collect();
        let Some((engine, mut steps)) = learn(HalfWord::new(prime), layout, &image, hilbert, pace)?
        else {
            return Ok(None);
        };
        let homogeneous = steps.len();
        let (last, _) = engine.dehomogenize(plain)?.last_step(pace)?;
        let leads: HashSet<u32> = last.columns.iter().map(|columns| columns[0]).collect();
        let reduced = last.matrix.is_reduced(&leads);
        let mut result = Vec::with_capacity(last.columns.len());
        for (index, columns) in last.columns.iter().enumerate().rev() {
            let mut exponents = Vec::with_capacity(columns.len() * (plain.variables + 1));
            for &column in columns {
                exponents.extend(plain.unpack(last.matrix.monomial(plain, column))?);
            }
            let number = if reduced {
                last.matrix.polynomial(last.matrix.lower()[index])
            } else {
                last.first + index
            };
            result.push((number, exponents));
        }
        if !reduced {
            steps.push(last);
        }
        Ok(Some(Trace {
            engine,
            steps,
            homogeneous,
            result,
        }))
    }

    /// The basis modulo these primes after the generators, or `None` when
    /// the steps do not fit one of them. The generators are in the engine's
    /// order.
    pub(super) fn repeat(
        &self,
        generators: &[Vec<Integer>],
        primes: [Modulus; LANES],
        pace: &Pace<'_>,
    ) -> Result<Option<Image>, Stop> {
        let field = Lanes::new(primes);
        let mut polynomials = Vec::with_capacity(generators.len());
        for generator in generators {
            pace.charge(LANES as u64 * work_of_residues(generator))?;
            let Some((_, polynomial)) = monic(field, generator, primes) else {
                return Ok(None);
            };
            polynomials.push(polynomial);
        }
        let fits = replay(field, &self.steps, &mut polynomials, pace)?;
        Ok(fits.then_some(polynomials))
    }
}

/// Repeat the steps of a computation over another field, for the monic
/// generators in the engine's order that `polynomials` starts with, and
/// append what each step finds. Whether all of it has the same monomials.
pub(in crate::groebner::f4) fn replay<F: Field>(
    field: F,
    steps: &[Step],
    polynomials: &mut Vec<Vec<F::Coefficient>>,
    pace: &Pace<'_>,
) -> Result<bool, Stop> {
    for step in steps {
        pace.check()?;
        let (found, _) = step
            .matrix
            .echelon(field, polynomials, &step.useful, usize::MAX, pace)?;
        let fits = found.len() == step.columns.len()
            && found
                .iter()
                .zip(&step.columns)
                .all(|(row, columns)| row.columns == *columns && field.is_one(row.coefficients[0]));
        if !fits {
            return Ok(false);
        }
        polynomials.extend(found.into_iter().map(|row| row.coefficients));
    }
    Ok(true)
}

/// The leading coefficient of a polynomial modulo several primes, and its
/// coefficients divided by that. `None` if one of the primes divides it.
#[allow(clippy::type_complexity)]
pub(super) fn monic(
    field: Lanes<LANES>,
    coefficients: &[Integer],
    primes: [Modulus; LANES],
) -> Option<([u32; LANES], Vec<[u32; LANES]>)> {
    let image: Vec<[u32; LANES]> = coefficients
        .iter()
        .map(|c| primes.map(|prime| residue(c, prime)))
        .collect();
    let lead = *image.first()?;
    if lead.contains(&0) {
        return None;
    }
    let scale = field.inverse(lead)?;
    let monic = image.iter().map(|&c| field.multiply(c, scale)).collect();
    Some((lead, monic))
}
