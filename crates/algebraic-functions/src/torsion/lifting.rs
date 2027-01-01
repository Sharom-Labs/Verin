//! The function of a principal divisor from its images modulo large primes.
//!
//! Over `L` the powers of ideals that define the function have far larger
//! coefficients than the function itself. Modulo a prime that splits
//! completely in `L` they cost little, and the function is unique up to a
//! constant, so its images at the prime ideals above `p`, normalized in the
//! same way, are images of one function over `L`. Interpolation at the
//! roots of the modulus gives its coefficients modulo `p`, the Chinese
//! remainder theorem modulo a product of primes, and rational
//! reconstruction (Wang 1981) over ℚ.
//!
//! What comes out is a candidate. The caller proves that it is right.

use std::cmp::Ordering;

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::reduction::is_prime;
use super::{DivisorPair, GoodReductions};
use crate::error::{Error, Result};
use crate::field::{AlgebraicExtension, BaseField, Field, PrimeField};
use crate::function_field::{Element, FunctionField};
use crate::outcome::Place;
use crate::polynomial::{self, Polynomial};

/// Products of residues below this stay inside 64 bits.
const LARGEST_PRIME: u64 = (1 << 31) - 1;

/// Primes that are used at most; about nine digits each.
const PRIMES: usize = 200;

pub(super) enum Lifted<E> {
    /// The images fit together over several primes.
    Candidate(Element<Polynomial<E>>),
    /// The multiple is not principal at this place, so it is not over `L`.
    NotPrincipal(Place),
    /// Too few primes, or a base without reconstruction.
    Nothing,
}

/// The function of `order` times the divisor.
pub(super) fn lifted_function<K: BaseField>(
    curve: &FunctionField<K>,
    extended: &FunctionField<AlgebraicExtension<K>>,
    divisor: &DivisorPair<Polynomial<K::Element>>,
    order: usize,
) -> Result<Lifted<K::Element>> {
    let base = curve.constants();
    let constants = extended.constants();
    if base.letters() > 0 {
        return Ok(Lifted::Nothing);
    }
    let reductions = GoodReductions::new(curve, constants, LARGEST_PRIME)?;
    let mut known: Option<Images> = None;
    let mut candidate: Option<Vec<Vec<K::Element>>> = None;
    let mut used = 0;
    let mut prime = LARGEST_PRIME + 2;
    while used < PRIMES {
        base.run().check()?;
        prime -= 2;
        if prime < LARGEST_PRIME / 2 {
            return Ok(Lifted::Nothing);
        }
        if !is_prime(prime) {
            continue;
        }
        let place = Place {
            prime,
            letters: Vec::new(),
        };
        let above = reductions.above(&place)?;
        if above.len() != constants.degree() {
            continue;
        }
        let mut images = Vec::with_capacity(above.len());
        for reduced in &above {
            let Some(pair) = reduced.divisor(divisor)? else {
                break;
            };
            let field = &reduced.curve;
            let difference =
                field.multiply_ideals(&pair.zeros, &field.invert_ideal(&pair.poles)?)?;
            let multiple = field.power_of_ideal(&difference, order)?;
            let Some(function) = field.function_regular_at_infinity(&multiple)? else {
                return Ok(Lifted::NotPrincipal(place));
            };
            images.push((reduced.generator(), normalized(field, &function)?));
        }
        if images.len() != above.len() {
            continue;
        }
        let field = PrimeField::new(base.run(), prime)?;
        let Some((shape, residues)) = interpolated(&field, &images)? else {
            continue;
        };
        used += 1;
        // A shape can only shrink modulo a prime, and it does so for
        // finitely many.
        match known.as_ref().map(|images| shape.cmp(&images.shape)) {
            Some(Ordering::Less) => continue,
            Some(Ordering::Greater) | None => {
                known = Some(Images::new(shape, &residues));
                candidate = None;
            }
            Some(Ordering::Equal) => {}
        }
        let Some(images) = known.as_mut() else {
            continue;
        };
        if let Some(found) = &candidate
            && agrees(base, &field, found, &residues)?
        {
            let element = images.element(extended, found)?;
            return Ok(Lifted::Candidate(element));
        }
        images.take_in(&field, &residues)?;
        candidate = images.reconstructed(base)?;
    }
    Ok(Lifted::Nothing)
}

/// The function divided by the leading coefficient of its first nonzero
/// coordinate.
fn normalized(
    field: &FunctionField<PrimeField<'_>>,
    function: &Element<u64>,
) -> Result<Element<u64>> {
    let k = field.constants();
    let first = function
        .numerators()
        .iter()
        .find(|entry| !entry.is_zero())
        .ok_or(Error::Internal("a generator is zero"))?;
    field.scale(function, &k.inverse(&first.leading_coefficient(k))?)
}

/// The lengths of the numerators and then of the denominator.
type Shape = Vec<usize>;

/// For each coefficient, in the order of the shape, its residues as the
/// coefficients of a polynomial in the generator of the constants.
type Residues = Vec<Vec<u64>>;

/// Interpolates images at the roots of the modulus; `None` when they have
/// different shapes.
fn interpolated(
    field: &PrimeField<'_>,
    images: &[(u64, Element<u64>)],
) -> Result<Option<(Shape, Residues)>> {
    let parts = |element: &Element<u64>| -> Vec<Polynomial<u64>> {
        let mut parts = element.numerators().to_vec();
        parts.push(element.denominator().clone());
        parts
    };
    let length = |p: &Polynomial<u64>| p.coefficients().len();
    let points: Vec<u64> = images.iter().map(|(root, _)| *root).collect();
    let values: Vec<Vec<Polynomial<u64>>> =
        images.iter().map(|(_, element)| parts(element)).collect();
    let Some(first) = values.first() else {
        return Ok(None);
    };
    let shape: Shape = first.iter().map(length).collect();
    if values
        .iter()
        .any(|other| other.iter().map(length).ne(shape.iter().copied()))
    {
        return Ok(None);
    }
    let mut residues = Vec::with_capacity(shape.iter().sum());
    for (part, &length) in shape.iter().enumerate() {
        for power in 0..length {
            let column: Vec<u64> = values
                .iter()
                .map(|parts| parts[part].coefficient(field, power))
                .collect();
            let found = polynomial::interpolate(field, &points, &column)?;
            residues.push(
                (0..points.len())
                    .map(|index| found.coefficient(field, index))
                    .collect(),
            );
        }
    }
    Ok(Some((shape, residues)))
}

/// Residues modulo a product of primes.
struct Images {
    shape: Shape,
    modulus: Integer,
    residues: Vec<Vec<Integer>>,
}

impl Images {
    /// Nothing known yet: everything is zero modulo 1.
    fn new(shape: Shape, like: &[Vec<u64>]) -> Self {
        Images {
            shape,
            modulus: Integer::ONE,
            residues: like
                .iter()
                .map(|entry| vec![Integer::ZERO; entry.len()])
                .collect(),
        }
    }

    /// The Chinese remainder theorem with one more prime.
    fn take_in(&mut self, field: &PrimeField<'_>, residues: &[Vec<u64>]) -> Result<()> {
        let run = field.run();
        let inverse = field.inverse(&field.reduce_integer(&self.modulus)?)?;
        for (known, new) in self
            .residues
            .iter_mut()
            .flatten()
            .zip(residues.iter().flatten())
        {
            let missing = field.subtract(new, &field.reduce_integer(known)?)?;
            let factor = Integer::from_u64(field.multiply(&missing, &inverse)?);
            *known = known.add(&self.modulus.multiply(&factor, run)?);
        }
        self.modulus = self
            .modulus
            .multiply(&Integer::from_u64(field.prime()), run)?;
        Ok(())
    }

    fn reconstructed<K: BaseField>(&self, base: &K) -> Result<Option<Vec<Vec<K::Element>>>> {
        let mut values = Vec::with_capacity(self.residues.len());
        for entry in &self.residues {
            let mut value = Vec::with_capacity(entry.len());
            for residue in entry {
                match base.reconstruct(residue, &self.modulus)? {
                    Some(found) => value.push(found),
                    None => return Ok(None),
                }
            }
            values.push(value);
        }
        Ok(Some(values))
    }

    fn element<K: BaseField>(
        &self,
        extended: &FunctionField<AlgebraicExtension<K>>,
        values: &[Vec<K::Element>],
    ) -> Result<Element<Polynomial<K::Element>>> {
        let constants = extended.constants();
        let mut entries = values.iter();
        let mut parts = Vec::with_capacity(self.shape.len());
        for &length in &self.shape {
            let coefficients = entries
                .by_ref()
                .take(length)
                .map(|value| Polynomial::new(constants.base(), value.clone()))
                .collect();
            parts.push(Polynomial::new(constants, coefficients));
        }
        let denominator = parts
            .pop()
            .ok_or(Error::Internal("a function has no denominator"))?;
        extended.element(parts, denominator)
    }
}

/// Whether the values have these residues.
fn agrees<K: BaseField>(
    base: &K,
    field: &PrimeField<'_>,
    values: &[Vec<K::Element>],
    residues: &[Vec<u64>],
) -> Result<bool> {
    for (value, residue) in values.iter().flatten().zip(residues.iter().flatten()) {
        if base.image(value, field, &[])? != Some(*residue) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The fraction `r/t` with `r ≡ t · residue`, `2 r² ≤ modulus`, and
/// `2 t² ≤ modulus`, which is unique if there is one (Wang 1981).
pub(crate) fn rational_reconstruction(
    residue: &Integer,
    modulus: &Integer,
    run: &Run,
) -> Result<Option<(Integer, Integer)>> {
    let two = Integer::from_i64(2);
    let small = |value: &Integer| -> Result<bool> {
        Ok(value.multiply(value, run)?.multiply(&two, run)? <= *modulus)
    };
    let (_, mut r1) = residue.divide_floor(modulus, run)?;
    let mut r0 = modulus.clone();
    let (mut t0, mut t1) = (Integer::ZERO, Integer::ONE);
    while !small(&r1)? {
        run.check()?;
        let (quotient, rest) = r0.divide_floor(&r1, run)?;
        let t = t0.subtract(&quotient.multiply(&t1, run)?);
        (r0, r1, t0, t1) = (r1, rest, t1, t);
    }
    if !small(&t1)? || r1.gcd(&t1, run)? != Integer::ONE {
        return Ok(None);
    }
    Ok(Some(if t1.is_negative() {
        (r1.negate(), t1.negate())
    } else {
        (r1, t1)
    }))
}
