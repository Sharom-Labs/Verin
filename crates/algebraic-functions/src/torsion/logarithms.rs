//! Whether a differential is a sum of logarithmic derivatives, decided at
//! one place.
//!
//! Let `ω` have simple poles and the residues `Σ βⱼ Dⱼ`, the `βⱼ` linearly
//! independent over ℚ. If `ω` is the differential of something elementary,
//! then every class `Dⱼ` is torsion, and with the order `mⱼ` and a function
//! `uⱼ` with the divisor `mⱼ Dⱼ`, `ω = Σ (βⱼ/mⱼ) duⱼ/uⱼ`. At a place of good
//! reduction `mⱼ` is the order of the reduced class, and `uⱼ`, scaled to be
//! a unit at the generic point of the special fiber, reduces to a function
//! with the reduced divisor, which is unique up to a constant factor. So if
//! `ω` and the `βⱼ` are integral there and the prime divides no `mⱼ`, the
//! same identity holds for the reductions. Hence one place where it fails
//! proves that `ω` has no elementary integral. No function over `L` is
//! needed.

use super::divisor::reduced_differential;
use super::{GoodReductions, ReducibleDivisor, ResidueData, ResidueDivisor, function_modulo};
use crate::derivation::{BasisDerivatives, OrdinaryDerivation};
use crate::error::{Error, Result};
use crate::field::{AlgebraicExtension, BaseField, Field};
use crate::function_field::FunctionField;
use crate::images::{LARGEST_PRIME, is_prime};
use crate::outcome::{OrderModulo, Place};
use crate::polynomial::Polynomial;

/// Places where the identity holds before it is believed. The belief is no
/// proof; the integral made from it is checked by its derivative.
const HOLDING_PLACES: usize = 2;

/// Places that are tried at most.
const PLACES: usize = 200;

pub(crate) enum Comparison {
    /// The identity holds at some places.
    Holds,
    /// It fails at one place, which is a proof.
    Fails,
    /// The multiple of the divisor with this index is not principal at this
    /// place, so its class is not torsion.
    NotPrincipal(usize, Place),
    /// No place could be used.
    Nothing,
}

/// What one element `βⱼ` of the basis of the residues contributes.
pub(crate) struct ResidueClass<'a, K: Field> {
    /// `βⱼ`.
    pub(crate) coefficient: Polynomial<K::Element>,
    /// `Dⱼ`.
    pub(crate) divisor: ResidueDivisor<'a, K>,
    /// The order of `Dⱼ` if it is torsion.
    pub(crate) order: OrderModulo,
}

/// Compares the differential of the residues with its logarithms, for a
/// base without letters.
pub(crate) fn compare_logarithms<K: BaseField>(
    curve: &FunctionField<K>,
    derivatives: &BasisDerivatives<K::Element>,
    constants: &AlgebraicExtension<K>,
    residues: &ResidueData<K>,
    classes: &[ResidueClass<'_, K>],
) -> Result<Comparison> {
    let reductions = GoodReductions::new(curve, constants, LARGEST_PRIME)?;
    let mut holding = 0;
    let mut prime = LARGEST_PRIME + 2;
    let mut tried = 0;
    'places: while tried < PLACES && prime > LARGEST_PRIME / 2 {
        curve.constants().run().check()?;
        prime -= 2;
        if !is_prime(prime) {
            continue;
        }
        tried += 1;
        let place = Place {
            prime,
            letters: Vec::new(),
        };
        let Some(reduced) = reductions.above(&place)?.into_iter().next() else {
            continue;
        };
        let field = &reduced.curve;
        let k = field.constants();
        let Some(mut rest) = reduced_differential(&reduced, &residues.differential)? else {
            continue;
        };
        let image = |c: &K::Element| reduced.of_base(c);
        let Some(derivatives) = derivatives.with_constants(k, &image)? else {
            continue;
        };
        for (index, class) in classes.iter().enumerate() {
            let order = class.order.order;
            let order_value = k.integer(
                i64::try_from(order).map_err(|_| Error::Internal("an order overflowed"))?,
            )?;
            let (Some(coefficient), Some(sum)) = (
                reduced.of_constants(&class.coefficient)?,
                class.divisor.reduced(&reduced)?,
            ) else {
                continue 'places;
            };
            if k.is_zero(&order_value) {
                continue 'places;
            }
            let Some(function) = function_modulo(field, &sum, order)? else {
                return Ok(Comparison::NotPrincipal(index, place));
            };
            let term =
                field.logarithmic_derivative(&derivatives, &OrdinaryDerivation, &function)?;
            let term = field.scale(&term, &k.divide(&coefficient, &order_value)?)?;
            rest = field.subtract(&rest, &term)?;
        }
        if !rest.is_zero() {
            return Ok(Comparison::Fails);
        }
        holding += 1;
        if holding == HOLDING_PLACES {
            break;
        }
    }
    Ok(if holding > 0 {
        Comparison::Holds
    } else {
        Comparison::Nothing
    })
}
