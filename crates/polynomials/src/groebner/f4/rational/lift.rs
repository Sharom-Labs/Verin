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

/// The values modulo several primes.
struct Images {
    primes: Vec<Modulus>,
    /// For each prime the values of all groups, one after the other.
    values: Vec<Vec<u32>>,
}

/// What the computation modulo some further primes gave.
pub(super) enum Further {
    /// For each prime the values to lift, one polynomial after the other.
    Images(Vec<(Modulus, Vec<u32>)>),
    /// One of the primes does not fit the first one, or the other way round.
    Misfit,
    /// There are no primes left.
    Exhausted,
}

/// Numbers over a common denominator: that first, without a common factor.
pub(super) type Lifted = Vec<Vec<Integer>>;

/// `None` when there are not enough primes, or too many that do not fit the
/// first one.
pub(super) fn candidate(
    trace: &Trace,
    generators: &[Vec<Integer>],
    primes: &mut Primes<'_>,
    pace: &Pace<'_>,
) -> Result<Option<Candidate>, Stop> {
    let sizes: Vec<usize> = trace
        .steps
        .iter()
        .flat_map(|step| &step.columns)
        .map(|columns| columns.len() - 1)
        .collect();
    let further = || -> Result<Further, Stop> {
        let Some(batch) = primes.batch(pace)? else {
            return Ok(Further::Exhausted);
        };
        let Some(image) = trace.repeat(generators, batch, pace)? else {
            return Ok(Further::Misfit);
        };
        // The leading coefficients are 1.
        let basis = &image[trace.engine.inputs..];
        let values = |lane: usize| -> Vec<u32> {
            let tails = basis.iter().flat_map(|polynomial| &polynomial[1..]);
            tails.map(|coefficient| coefficient[lane]).collect()
        };
        let images = batch.into_iter().enumerate();
        Ok(Further::Images(
            images.map(|(lane, prime)| (prime, values(lane))).collect(),
        ))
    };
    let Some((mut found, primes)) = lifted(&sizes, further, pace)? else {
        return Ok(None);
    };
    let mut polynomials = generators.to_vec();
    polynomials.append(&mut found);
    Ok(Some(Candidate {
        polynomials,
        primes,
    }))
}

/// Groups of rational numbers, of the sizes `sizes`, from their images modulo
/// primes, each group over its own denominator. They fit all the images;
/// nothing else is known about them. `None` as for [`candidate`]. Each call
/// of `further` gives the images for one or more primes.
pub(super) fn lifted(
    sizes: &[usize],
    mut further: impl FnMut() -> Result<Further, Stop>,
    pace: &Pace<'_>,
) -> Result<Option<(Lifted, Vec<Modulus>)>, Stop> {
    let mut images = Images {
        primes: Vec::new(),
        values: Vec::new(),
    };
    let mut found: Lifted = Vec::new();
    // The values of the groups found.
    let mut start = 0;
    let mut misfits = 0;
    let mut enough = LANES;
    loop {
        pace.check()?;
        match further()? {
            Further::Exhausted => return Ok(None),
            Further::Misfit => {
                misfits += 1;
                if misfits > 1 && images.primes.len() < LANES * misfits {
                    return Ok(None);
                }
                continue;
            }
            Further::Images(new) => {
                for (prime, values) in new {
                    images.primes.push(prime);
                    images.values.push(values);
                }
            }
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
            let Some(group) = images.lift(&remainders, start..start + size, pace)? else {
                break;
            };
            start += size;
            found.push(group);
        }
        if found.len() == sizes.len() {
            return Ok(Some((found, images.primes)));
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

    /// The values of a group as integers without a common factor, with their
    /// denominator first: `None` if there are too few primes. For a monic
    /// polynomial these are its coefficients after a multiplication.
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
        let mut scale = vec![1; self.primes.len()];
        let mut values: Vec<Integer> = Vec::with_capacity(range.len());
        for index in range {
            // The value times the denominator so far.
            let images = self.primes.iter().zip(&self.values).zip(&scale);
            let residues = images.map(|((&prime, values), &scale)| {
                HalfWord::new(prime).multiply(values[index], scale)
            });
            let scaled = remainders.combine(residues, pace)?;
            pace.charge(work)?;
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
            pace.charge(self.primes.len() as u64 * limbs)?;
            for (scale, &prime) in scale.iter_mut().zip(&self.primes) {
                *scale = residue(&denominator, prime);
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
