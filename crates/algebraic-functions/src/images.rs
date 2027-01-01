//! Numbers from their residues modulo several primes: the Chinese remainder
//! theorem and rational reconstruction (Wang 1981).
//!
//! What comes out is a candidate, to be proved by other means.

use verin_arithmetic::Integer;
use verin_execution::Run;

use crate::error::Result;
use crate::field::{BaseField, Field, PrimeField};

/// Products of residues below this stay inside 64 bits.
pub(crate) const LARGEST_PRIME: u64 = (1 << 31) - 1;

/// Residues modulo a product of primes of several vectors.
pub(crate) struct Images {
    modulus: Integer,
    residues: Vec<Vec<Integer>>,
}

impl Images {
    /// Nothing known yet: everything is zero modulo 1.
    pub(crate) fn new(like: &[Vec<u64>]) -> Self {
        Images {
            modulus: Integer::ONE,
            residues: like
                .iter()
                .map(|entry| vec![Integer::ZERO; entry.len()])
                .collect(),
        }
    }

    /// The Chinese remainder theorem with one more prime.
    pub(crate) fn take_in(&mut self, field: &PrimeField<'_>, residues: &[Vec<u64>]) -> Result<()> {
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

    pub(crate) fn reconstructed<K: BaseField>(
        &self,
        base: &K,
    ) -> Result<Option<Vec<Vec<K::Element>>>> {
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
}

/// Whether the values have these residues.
pub(crate) fn agrees<K: BaseField>(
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

pub(crate) fn is_prime(value: u64) -> bool {
    let mut divisor = 2;
    while divisor * divisor <= value {
        if value.is_multiple_of(divisor) {
            return false;
        }
        divisor += 1;
    }
    value >= 2
}
