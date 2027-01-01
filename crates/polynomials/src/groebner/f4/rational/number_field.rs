//! Bases over a number field from bases modulo primes.
//!
//! Modulo a prime `p` the field `Q[z]/(m)` becomes the ring `GF(p)[z]/(m)`.
//! It need not be a field ([`Extension`]). F4 runs in it, and the steps of the
//! first prime are repeated for others. Each coefficient consists of as many
//! rational numbers as `m` has degrees, and they are lifted like those of a
//! basis over the rationals. The result is proved by exact arithmetic in the
//! number field ([`certify`]), so no prime has to be a good one.

use verin_arithmetic::{Integer, Rational};
use verin_number_theory::Modulus;

use super::super::super::certify::{self, homogeneous};
use super::super::super::coefficients::Coefficients;
use super::super::super::graded::plain;
use super::super::super::number_field::NumberField;
use super::super::super::reduction::Element;
use super::super::super::sparse::Sparse;
use super::super::engine::{Engine, learn};
use super::super::extension::Extension;
use super::super::field::Field;
use super::super::monomials::{FIELD_WIDTHS, Layout};
use super::super::pace::{Pace, Stop};
use super::ATTEMPTS;
use super::lift::{Further, lifted};
use super::primes::{LANES, Primes, residue, work_of_residues};
use super::trace::replay;
use crate::{MonomialOrder, PolynomialError, RationalPolynomial};

/// The largest degree of a field that F4 takes.
const LARGEST_DEGREE: usize = 16;

/// A polynomial whose coefficients are integer polynomials in `z`, the
/// constants first.
type Integral = Sparse<Vec<Integer>>;

/// The reduced basis; the order is the lexicographic or the graded reverse
/// lexicographic one. `None` when F4 gives up.
pub(in crate::groebner::f4) fn basis(
    field: &NumberField<'_>,
    inputs: &[Sparse<RationalPolynomial>],
    width: usize,
    order: MonomialOrder,
    defining: &[Integer],
    pace: &Pace<'_>,
) -> Result<Option<Vec<Sparse<RationalPolynomial>>>, Stop> {
    if field.degree() > LARGEST_DEGREE {
        return Ok(None);
    }
    let inputs: Vec<&Sparse<RationalPolynomial>> = inputs.iter().filter(|f| !f.is_zero()).collect();
    if inputs.iter().any(|f| f.is_constant()) {
        let mut one = Sparse::zero(width);
        one.push(&vec![0; width], field.one());
        return Ok(Some(vec![one]));
    }
    let generators: Vec<_> = inputs.iter().map(|f| homogeneous(f)).collect();
    let mut integral = Vec::with_capacity(generators.len());
    for generator in &generators {
        integral.push(cleared(generator, pace)?);
    }
    let problem = Problem {
        field,
        defining,
        order,
        generators: &generators,
        integral: &integral,
    };
    for bits in FIELD_WIDTHS {
        let layout = Layout::homogeneous(width - 1, bits, order);
        let result = match field.degree() {
            0..=2 => problem.attempts::<2>(&layout, pace),
            3..=4 => problem.attempts::<4>(&layout, pace),
            5..=8 => problem.attempts::<8>(&layout, pace),
            _ => problem.attempts::<LARGEST_DEGREE>(&layout, pace),
        };
        match result {
            Err(Stop::Overflow) => {}
            result => return result,
        }
    }
    Ok(None)
}

/// The polynomial times a common denominator of its coefficients.
fn cleared(polynomial: &Sparse<RationalPolynomial>, pace: &Pace<'_>) -> Result<Integral, Stop> {
    let run = pace.run();
    let mut common = Integer::ONE;
    let values = || {
        polynomial
            .coefficients
            .iter()
            .flat_map(|c| c.coefficients())
    };
    for value in values() {
        let denominator = value.denominator();
        let shared = common.gcd(denominator, run)?;
        common.multiply_assign(&denominator.divide_floor(&shared, run)?.0, run)?;
    }
    let mut result = Sparse::with_capacity(polynomial.width, polynomial.len());
    for (index, coefficient) in polynomial.coefficients.iter().enumerate() {
        let mut integral = Vec::with_capacity(coefficient.coefficients().len());
        for value in coefficient.coefficients() {
            let (factor, _) = common.divide_floor(value.denominator(), run)?;
            integral.push(value.numerator().multiply(&factor, run)?);
        }
        result.push(polynomial.row(index), integral);
    }
    Ok(result)
}

/// The ring modulo a prime and the generators there.
type Image<const N: usize> = (Extension<N>, Vec<Sparse<[u32; N]>>);

struct Problem<'a> {
    field: &'a NumberField<'a>,
    defining: &'a [Integer],
    order: MonomialOrder,
    /// Homogeneous.
    generators: &'a [Sparse<RationalPolynomial>],
    /// The same without denominators.
    integral: &'a [Integral],
}

impl Problem<'_> {
    fn attempts<const N: usize>(
        &self,
        layout: &Layout,
        pace: &Pace<'_>,
    ) -> Result<Option<Vec<Sparse<RationalPolynomial>>>, Stop> {
        // No prime divides the leading coefficient of `m`.
        let mut lead = Sparse::zero(1);
        lead.push(&[0], self.defining[self.defining.len() - 1].clone());
        let lead = [lead];
        let mut primes = Primes::new(&lead);
        for _ in 0..ATTEMPTS {
            let Some(prime) = primes.next(pace)? else {
                break;
            };
            let Some((ring, images)) = self.image::<N>(prime, pace)? else {
                continue;
            };
            let learned = match learn(ring, layout, &images, None, pace) {
                Ok(Some(learned)) => learned,
                Ok(None) | Err(Stop::Failed(PolynomialError::NotInvertible)) => continue,
                Err(stop) => return Err(stop),
            };
            let (engine, steps) = learned;
            let degree = self.field.degree();
            let basis = &engine.monomials[engine.inputs..];
            let sizes: Vec<usize> = basis
                .iter()
                .map(|monomials| degree * (monomials.len() - 1))
                .collect();
            let further = || -> Result<Further, Stop> {
                let mut batch = Vec::with_capacity(LANES);
                while batch.len() < LANES {
                    let Some(prime) = primes.next(pace)? else {
                        return Ok(Further::Exhausted);
                    };
                    let Some((ring, images)) = self.image::<N>(prime, pace)? else {
                        return Ok(Further::Misfit);
                    };
                    let Some(mut polynomials) = monic(ring, &engine.origins, &images) else {
                        return Ok(Further::Misfit);
                    };
                    match replay(ring, &steps, &mut polynomials, pace) {
                        Ok(true) => {}
                        Ok(false) | Err(Stop::Failed(PolynomialError::NotInvertible)) => {
                            return Ok(Further::Misfit);
                        }
                        Err(stop) => return Err(stop),
                    }
                    let values = polynomials[engine.inputs..]
                        .iter()
                        .flat_map(|polynomial| &polynomial[1..])
                        .flat_map(|coefficient| coefficient[..degree].iter().copied())
                        .collect();
                    batch.push((prime, values));
                }
                Ok(Further::Images(batch))
            };
            let Some((groups, _)) = lifted(&sizes, further, pace)? else {
                continue;
            };
            let Some(candidate) = self.candidate(&engine, &groups, pace)? else {
                continue;
            };
            if certify::is_basis_of(self.field, self.order, self.generators, &candidate)? {
                let basis = certify::dehomogenized(self.field, self.order, &candidate)?;
                return Ok(Some(basis));
            }
        }
        Ok(None)
    }

    /// `None` if a coefficient vanishes modulo the prime, or the ring has
    /// another degree.
    fn image<const N: usize>(
        &self,
        prime: Modulus,
        pace: &Pace<'_>,
    ) -> Result<Option<Image<N>>, Stop> {
        let residues = |values: &[Integer]| -> Result<Vec<u32>, Stop> {
            pace.charge(work_of_residues(values))?;
            Ok(values.iter().map(|value| residue(value, prime)).collect())
        };
        let Some(ring) = Extension::<N>::new(prime, &residues(self.defining)?) else {
            return Ok(None);
        };
        let mut images = Vec::with_capacity(self.integral.len());
        for generator in self.integral {
            let mut coefficients = Vec::with_capacity(generator.len());
            for value in &generator.coefficients {
                let mut coefficient = [0; N];
                let residues = residues(value)?;
                coefficient[..residues.len()].copy_from_slice(&residues);
                if coefficient == [0; N] {
                    return Ok(None);
                }
                coefficients.push(coefficient);
            }
            images.push(Sparse {
                width: generator.width,
                exponents: generator.exponents.clone(),
                coefficients,
            });
        }
        Ok(Some((ring, images)))
    }

    /// The lifted groups as polynomials with the monomials of the first
    /// prime.
    fn candidate<const N: usize>(
        &self,
        engine: &Engine<Extension<N>>,
        groups: &[Vec<Integer>],
        pace: &Pace<'_>,
    ) -> Result<Option<Vec<Element<RationalPolynomial>>>, Stop> {
        let layout = &engine.layout;
        let degree = self.field.degree();
        let mut candidate = Vec::with_capacity(groups.len());
        for (monomials, group) in engine.monomials[engine.inputs..].iter().zip(groups) {
            let Some((denominator, values)) = group.split_first() else {
                return Ok(None);
            };
            let mut polynomial = Sparse::with_capacity(layout.variables + 1, monomials.len());
            for (index, &monomial) in monomials.iter().enumerate() {
                let coefficient = match index.checked_sub(1) {
                    None => self.field.one(),
                    Some(tail) => {
                        let mut parts = Vec::with_capacity(degree);
                        for value in &values[tail * degree..][..degree] {
                            let value =
                                Rational::new(value.clone(), denominator.clone(), pace.run())?;
                            parts.push(value);
                        }
                        RationalPolynomial::new(parts)
                    }
                };
                // Each image of it was not zero.
                if coefficient.is_zero() {
                    return Ok(None);
                }
                let row = layout.unpack(engine.table.words(layout, monomial))?;
                polynomial.push(&row, coefficient);
            }
            candidate.push(plain(polynomial));
        }
        Ok(Some(candidate))
    }
}

/// The generators as the engine orders them, with leading coefficient 1.
fn monic<F: Field>(
    field: F,
    origins: &[usize],
    images: &[Sparse<F::Coefficient>],
) -> Option<Vec<Vec<F::Coefficient>>> {
    origins
        .iter()
        .map(|&origin| {
            let coefficients = &images[origin].coefficients;
            let scale = field.inverse(coefficients[0])?;
            let scaled = coefficients.iter().map(|&c| field.multiply(c, scale));
            Some(scaled.collect())
        })
        .collect()
}
