//! A candidate for the basis over the rationals from its images modulo
//! primes.

use std::ops::Range;

use verin_arithmetic::Integer;
use verin_number_theory::Modulus;

use super::super::field::{Field, HalfWord};
use super::super::pace::{Pace, Stop};
use super::more;
use super::primes::{LANES, Primes, residue, work_of_residues};
use super::remainders::Remainders;
use super::trace::Trace;

/// Bits that a reconstructed number has to leave unused, so that an
/// accident is unlikely. The proof would notice it.
pub(super) const SPARE_BITS: u64 = 24;

/// A basis over the rationals that fits all the images. Whether it is right
/// remains to be proved.
pub(super) struct Candidate {
    /// The generators and then the basis: integer coefficients without a
    /// common factor, the leading one first and, in the basis, positive.
    pub(super) polynomials: Vec<Vec<Integer>>,
    pub(super) primes: Vec<Modulus>,
}

/// The basis modulo several primes.
struct Images {
    primes: Vec<Modulus>,
    /// For each prime the coefficients of the basis polynomials, one after
    /// the other, without the leading ones.
    values: Vec<Vec<u32>>,
}

/// `None` when there are not enough primes, or too many that do not fit the
/// first one.
pub(super) fn candidate(
    trace: &Trace,
    generators: &[Vec<Integer>],
    primes: &mut Primes<'_>,
    pace: &Pace<'_>,
) -> Result<Option<Candidate>, Stop> {
    let mut images = Images {
        primes: Vec::new(),
        values: Vec::new(),
    };
    let sizes: Vec<usize> = trace
        .steps
        .iter()
        .flat_map(|step| &step.columns)
        .map(|columns| columns.len() - 1)
        .collect();
    let mut found: Vec<Vec<Integer>> = Vec::new();
    // The coefficients of the polynomials found.
    let mut start = 0;
    let mut misfits = 0;
    let mut enough = LANES;
    loop {
        pace.check()?;
        let Some(batch) = primes.batch(pace)? else {
            return Ok(None);
        };
        let Some(image) = trace.repeat(generators, batch, pace)? else {
            // One of these primes does not fit the first one, or the other
            // way round.
            misfits += 1;
            if misfits > 1 && images.primes.len() < LANES * misfits {
                return Ok(None);
            }
            continue;
        };
        let basis = &image[trace.engine.inputs..];
        for (lane, prime) in batch.into_iter().enumerate() {
            images.primes.push(prime);
            images.values.push(
                basis
                    .iter()
                    .flat_map(|polynomial| &polynomial[1..])
                    .map(|coefficient| coefficient[lane])
                    .collect(),
            );
        }
        if images.primes.len() < enough {
            continue;
        }
        enough = more(images.primes.len());
        // What earlier primes gave has to fit the latest ones.
        if !images.fit(&found, pace)? {
            found.clear();
            start = 0;
        }
        let remainders = Remainders::new(&images.primes, 0, pace)?;
        while found.len() < sizes.len() {
            let size = sizes[found.len()];
            let Some(polynomial) = images.lift(&remainders, start..start + size, pace)? else {
                break;
            };
            start += size;
            found.push(polynomial);
        }
        if found.len() == sizes.len() {
            let mut polynomials = generators.to_vec();
            polynomials.append(&mut found);
            return Ok(Some(Candidate {
                polynomials,
                primes: images.primes,
            }));
        }
    }
}

impl Images {
    /// Whether the first polynomials are `found` modulo the latest primes.
    fn fit(&self, found: &[Vec<Integer>], pace: &Pace<'_>) -> Result<bool, Stop> {
        let latest = self.primes.iter().zip(&self.values).rev().take(LANES);
        for (&prime, values) in latest {
            let field = HalfWord::new(prime);
            let mut at = 0;
            for polynomial in found {
                pace.charge(work_of_residues(polynomial))?;
                let lead = residue(&polynomial[0], prime);
                let tail = &polynomial[1..];
                let fits = tail
                    .iter()
                    .zip(&values[at..])
                    .all(|(c, &value)| residue(c, prime) == field.multiply(lead, value));
                if lead == 0 || !fits {
                    return Ok(false);
                }
                at += tail.len();
            }
        }
        Ok(true)
    }

    /// The coefficients of a polynomial as integers without a common factor,
    /// the leading one first, from the residues of the monic one: `None` if
    /// there are too few primes.
    fn lift(
        &self,
        remainders: &Remainders,
        range: Range<usize>,
        pace: &Pace<'_>,
    ) -> Result<Option<Vec<Integer>>, Stop> {
        let run = pace.run();
        let available = remainders.bits();
        let limit = available.saturating_sub(SPARE_BITS) / 2;
        // Of a product or a quotient of numbers of this size.
        let limbs = 1 + available / 64;
        let work = 16 + limbs * limbs;
        let mut denominator = Integer::ONE;
        let mut values: Vec<Integer> = Vec::with_capacity(range.len());
        for index in range {
            let residues = self.values.iter().map(|values| values[index]);
            let value = remainders.combine(residues, pace)?;
            pace.charge(2 * work)?;
            let scaled = remainders.symmetric(&value.multiply(&denominator, run)?, pace)?;
            if scaled.bit_length() + SPARE_BITS <= available {
                values.push(scaled);
                continue;
            }
            // Another denominator: both parts have at most half of the bits.
            let Some(quotient) = remainders.fraction(&scaled, pace)? else {
                return Ok(None);
            };
            denominator.multiply_assign(quotient.denominator(), run)?;
            if denominator.bit_length() > limit || quotient.numerator().bit_length() > limit {
                return Ok(None);
            }
            for value in &mut values {
                pace.charge(work)?;
                value.multiply_assign(quotient.denominator(), run)?;
            }
            values.push(quotient.numerator().clone());
        }
        values.insert(0, denominator);
        let mut common = Integer::ZERO;
        for value in &values {
            pace.charge(remainders.work_of_euclid())?;
            common = common.gcd(value, run)?;
            if common == Integer::ONE {
                break;
            }
        }
        if common != Integer::ONE {
            for value in &mut values {
                pace.charge(work)?;
                *value = value.divide_floor(&common, run)?.0;
            }
        }
        Ok(Some(values))
    }
}
