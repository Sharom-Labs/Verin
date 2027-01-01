//! Divisors of degree 0 over `L`, and their reductions.

use crate::error::{Error, Result};
use crate::field::{AlgebraicExtension, BaseField, Field};
use crate::function_field::{Element, FunctionField, map_coordinates, map_polynomial};
use crate::ideal::Ideal;
use crate::polynomial::{self, Polynomial};
use crate::residues::{PolesByFactor, residue_divisor};

use super::ReducedCurve;

/// The divisor `zeros − poles`, both parts ideals of `O`, of degree 0.
#[derive(Clone, Debug)]
pub struct DivisorPair<E> {
    pub zeros: Ideal<E>,
    pub poles: Ideal<E>,
}

/// The divisor `Σ multiplicity · ideal` of degree 0, the ideals being
/// ideals of `O`.
///
/// It stays a sum as long as possible: over `L` the coefficients of a
/// product are far larger than those of its factors, and modulo a prime a
/// product costs little.
#[derive(Clone, Debug)]
pub struct DivisorSum<E> {
    pub parts: Vec<(Ideal<E>, i64)>,
}

impl<E: Clone + PartialEq + std::fmt::Debug> DivisorSum<E> {
    /// The degree of the positive part, after checking that the sum is of
    /// degree 0.
    pub(crate) fn degree_of_zeros(&self) -> Result<usize> {
        let (mut zeros, mut poles) = (0_usize, 0_usize);
        for (ideal, multiplicity) in &self.parts {
            if !ideal.denominator.is_constant() {
                return Err(Error::InvalidInput("a part is not an integral ideal"));
            }
            let degree = usize::try_from(ideal.degree())
                .map_err(|_| Error::Internal("an integral ideal has a negative degree"))?;
            let multiple = usize::try_from(multiplicity.unsigned_abs())
                .unwrap_or(usize::MAX)
                .saturating_mul(degree);
            let side = if *multiplicity > 0 {
                &mut zeros
            } else {
                &mut poles
            };
            *side = side.saturating_add(multiple);
        }
        if zeros != poles {
            return Err(Error::InvalidInput("a divisor does not have degree 0"));
        }
        Ok(zeros)
    }

    /// The products of the positive and of the negative part.
    pub fn multiplied_out<L: Field<Element = E>>(
        &self,
        field: &FunctionField<L>,
    ) -> Result<DivisorPair<E>> {
        let mut pair = DivisorPair {
            zeros: field.unit_ideal(),
            poles: field.unit_ideal(),
        };
        for (ideal, multiplicity) in &self.parts {
            let exponent = usize::try_from(multiplicity.unsigned_abs())
                .map_err(|_| Error::Internal("a multiplicity overflowed"))?;
            let power = field.power_of_ideal(ideal, exponent)?;
            let side = if *multiplicity > 0 {
                &mut pair.zeros
            } else {
                &mut pair.poles
            };
            *side = field.multiply_ideals(side, &power)?;
        }
        Ok(pair)
    }
}

/// A divisor of degree 0 over `L` that can be reduced.
pub trait ReducibleDivisor<K: BaseField> {
    /// The reduction at a place of good reduction; `None` when it does not
    /// follow from the reductions of the data, which happens at finitely
    /// many primes.
    fn reduced(&self, at: &ReducedCurve<'_, K>) -> Result<Option<DivisorSum<u64>>>;

    /// The divisor itself.
    fn exact(
        &self,
        extended: &FunctionField<AlgebraicExtension<K>>,
    ) -> Result<DivisorSum<Polynomial<K::Element>>>;
}

impl<K: BaseField> ReducibleDivisor<K> for DivisorSum<Polynomial<K::Element>> {
    fn reduced(&self, at: &ReducedCurve<'_, K>) -> Result<Option<DivisorSum<u64>>> {
        let image = |value: &Polynomial<K::Element>| at.of_constants(value);
        let mut parts = Vec::with_capacity(self.parts.len());
        for (ideal, multiplicity) in &self.parts {
            match ideal.with_constants(at.curve.constants(), &image)? {
                Some(ideal) => parts.push((ideal, *multiplicity)),
                None => return Ok(None),
            }
        }
        Ok(Some(DivisorSum { parts }))
    }

    fn exact(
        &self,
        _: &FunctionField<AlgebraicExtension<K>>,
    ) -> Result<DivisorSum<Polynomial<K::Element>>> {
        Ok(self.clone())
    }
}

/// The residues of a differential `H/D dx` over the base with simple poles:
/// where they are, and their values in `L`.
pub(crate) struct ResidueData<K: Field> {
    pub(crate) differential: Element<K::Element>,
    pub(crate) poles: Vec<PolesByFactor<K::Element>>,
    /// The values, each with its irreducible polynomial over the base.
    pub(crate) values: Vec<(Polynomial<K::Element>, Polynomial<K::Element>)>,
}

/// `Σ multiplicities[i] · δᵢ`, where `δᵢ` is the divisor of the residue
/// value `i` (see [`crate::residues`]).
///
/// The ideal `(support, (H − ρ D')ⁿ)` of the part of `δ_ρ` above a factor of
/// `D` can be taken from the reduced data when all degrees are right. Over
/// the local ring `R` the closure `I` of the ideal contains the module `J`
/// that the two generators span, so the reduction of `J` is contained in
/// that of `I` and has at least its degree, `deg δ_ρ`. Over all values `ρ`
/// at the places above the factor, zero included, these degrees add up to
/// `n · deg support`. If the degrees of the reductions of the `J` have the
/// same sum, then each of them is equal, and so are the ideals.
pub(crate) struct ResidueDivisor<'a, K: Field> {
    pub(crate) residues: &'a ResidueData<K>,
    pub(crate) multiplicities: Vec<i64>,
}

impl<K: BaseField> ReducibleDivisor<K> for ResidueDivisor<'_, K> {
    fn reduced(&self, at: &ReducedCurve<'_, K>) -> Result<Option<DivisorSum<u64>>> {
        let field = &at.curve;
        let constants = field.constants();
        let image = |c: &K::Element| at.of_base(c);
        let Some(differential) = reduced_differential(at, &self.residues.differential)? else {
            return Ok(None);
        };
        let mut parts = Vec::new();
        for part in &self.residues.poles {
            let Some(support) = map_polynomial(constants, &part.support, &image)? else {
                return Ok(None);
            };
            let mut degree = 0;
            if part.has_zero {
                degree += residue_divisor(field, &differential, &support, &0)?.degree();
            }
            for ((factor, value), multiplicity) in
                self.residues.values.iter().zip(&self.multiplicities)
            {
                if !part.residues.contains(factor) {
                    continue;
                }
                let Some(value) = at.of_constants(value)? else {
                    return Ok(None);
                };
                let ideal = residue_divisor(field, &differential, &support, &value)?;
                degree += ideal.degree();
                if *multiplicity != 0 {
                    parts.push((ideal, *multiplicity));
                }
            }
            if degree != (field.degree() * part.support.degree_or_zero()) as i64 {
                return Ok(None);
            }
        }
        Ok(Some(DivisorSum { parts }))
    }

    fn exact(
        &self,
        extended: &FunctionField<AlgebraicExtension<K>>,
    ) -> Result<DivisorSum<Polynomial<K::Element>>> {
        let constants = extended.constants();
        let differential = &self.residues.differential;
        let numerators = differential.numerators().iter();
        let differential = extended.element(
            numerators.map(|p| constants.embed_polynomial(p)).collect(),
            constants.embed_polynomial(differential.denominator()),
        )?;
        let mut parts = Vec::new();
        for part in &self.residues.poles {
            let support = constants.embed_polynomial(&part.support);
            for ((factor, value), multiplicity) in
                self.residues.values.iter().zip(&self.multiplicities)
            {
                if *multiplicity != 0 && part.residues.contains(factor) {
                    let ideal = residue_divisor(extended, &differential, &support, value)?;
                    parts.push((ideal, *multiplicity));
                }
            }
        }
        Ok(DivisorSum { parts })
    }
}

/// The reduction of a differential with a square-free denominator; `None`
/// when it is not integral or poles come together.
pub(crate) fn reduced_differential<K: BaseField>(
    at: &ReducedCurve<'_, K>,
    differential: &Element<K::Element>,
) -> Result<Option<Element<u64>>> {
    let constants = at.curve.constants();
    let image = |c: &K::Element| at.of_base(c);
    let Some(denominator) = map_polynomial(constants, differential.denominator(), &image)? else {
        return Ok(None);
    };
    let slope = polynomial::derivative(constants, &denominator)?;
    if denominator.degree() != differential.denominator().degree()
        || !polynomial::gcd(constants, &denominator, &slope)?.is_constant()
    {
        return Ok(None);
    }
    let Some(numerators) = map_coordinates(constants, differential.numerators(), &image)? else {
        return Ok(None);
    };
    let reduced = at.curve.element(numerators, denominator)?;
    // A common factor is a pole that disappears.
    let same = reduced.denominator().degree() == differential.denominator().degree();
    Ok(same.then_some(reduced))
}
