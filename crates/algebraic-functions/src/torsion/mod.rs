//! Whether a divisor of degree 0 has a principal multiple.
//!
//! Let the curve over the number field `L` have good reduction at a prime
//! ideal `𝔭` over an odd prime `p` that does not ramify in `L`. Then
//! reduction is injective on the torsion of the Jacobian variety: the
//! kernel of reduction on the points over the completion is a formal group
//! with no torsion when the ramification index is below `p − 1` (Katz 1981,
//! appendix; for elliptic curves Silverman 2009, IV.6.4 and VII.3.1). So a
//! torsion class has, over `L`, exactly the order `N` of its reduction.
//! Hence:
//!
//! - different orders at two such primes prove that the class is not
//!   torsion;
//! - with the order `N` at one prime, the class is torsion if and only if
//!   `N` times the divisor is principal, which a Riemann–Roch space decides.
//!
//! No bound for the order enters, only a limit on the work.

mod reduction;

use verin_arithmetic::Rational;

use crate::error::{Error, Result};
use crate::field::{Field, NumberField, PrimeField, RationalField};
use crate::function_field::{Element, FunctionField};
use crate::ideal::Ideal;
use crate::outcome::{IncompleteReason, Limits, OrderModulo, TorsionEvidence};
use crate::polynomial::Polynomial;

pub use reduction::{GoodReductions, ReducedCurve};

/// The divisor `zeros − poles`, both parts ideals of `O`, of degree 0.
#[derive(Clone, Debug)]
pub struct DivisorPair<E> {
    pub zeros: Ideal<E>,
    pub poles: Ideal<E>,
}

pub enum Torsion {
    /// `order · (zeros − poles)` is the divisor of `function`.
    Principal {
        order: usize,
        function: Element<Polynomial<Rational>>,
    },
    NotTorsion(TorsionEvidence),
    Incomplete(IncompleteReason),
}

/// Decides whether the class of `divisor` is torsion. `curve` is over ℚ
/// and `extended` is the same field over `constants`.
pub fn torsion<'r>(
    curve: &FunctionField<RationalField<'r>>,
    extended: &FunctionField<NumberField<'r>>,
    divisor: &DivisorPair<Polynomial<Rational>>,
    limits: &Limits,
) -> Result<Torsion> {
    let degree = usize::try_from(divisor.zeros.degree())
        .map_err(|_| Error::InvalidInput("the zeros are not an integral ideal"))?;
    if divisor.poles.degree() != divisor.zeros.degree() {
        return Err(Error::InvalidInput("a divisor does not have degree 0"));
    }
    if !divisor.zeros.denominator.is_constant() || !divisor.poles.denominator.is_constant() {
        return Err(Error::InvalidInput("the parts are not integral ideals"));
    }
    if degree > limits.divisor_degree {
        return Ok(Torsion::Incomplete(IncompleteReason::DivisorDegree {
            needed: degree,
            limit: limits.divisor_degree,
        }));
    }
    let largest = limits
        .torsion_order
        .min(limits.divisor_degree / degree.max(1));
    let mut first: Option<OrderModulo> = None;
    let mut too_large: Option<u64> = None;
    for reduced in GoodReductions::new(curve, extended.constants(), limits.prime)? {
        let reduced = reduced?;
        let Some(pair) = reduced.divisor(divisor)? else {
            continue;
        };
        let bound = first.map_or(largest, |found| found.order);
        let order = order_modulo(&reduced.curve, &pair, bound)?;
        match (first, order) {
            (None, None) => {
                // A smaller order at one more prime would show that the
                // class is not torsion.
                if too_large.is_some() {
                    break;
                }
                too_large = Some(reduced.prime);
            }
            (None, Some(order)) => {
                let found = OrderModulo {
                    prime: reduced.prime,
                    order,
                };
                // The order at the earlier prime is above `largest`.
                if let Some(second_prime) = too_large {
                    return Ok(Torsion::NotTorsion(TorsionEvidence::DifferentOrders {
                        first: found,
                        second_prime,
                        second_order: None,
                    }));
                }
                first = Some(found);
                // The test over L costs no more than a second prime.
                if order == 1 {
                    break;
                }
            }
            (Some(found), order) => {
                if order != Some(found.order) {
                    return Ok(Torsion::NotTorsion(TorsionEvidence::DifferentOrders {
                        first: found,
                        second_prime: reduced.prime,
                        second_order: order,
                    }));
                }
                break;
            }
        }
    }
    let Some(first) = first else {
        return Ok(Torsion::Incomplete(match too_large {
            Some(prime) => IncompleteReason::TorsionOrder {
                prime,
                limit: largest,
            },
            None => IncompleteReason::GoodPrimes {
                limit: limits.prime,
            },
        }));
    };
    let difference =
        extended.multiply_ideals(&divisor.zeros, &extended.invert_ideal(&divisor.poles)?)?;
    let multiple = extended.power_of_ideal(&difference, first.order)?;
    Ok(match extended.function_regular_at_infinity(&multiple)? {
        Some(function) => Torsion::Principal {
            order: first.order,
            function,
        },
        None => Torsion::NotTorsion(TorsionEvidence::MultipleNotPrincipal { first }),
    })
}

/// The least `m` from 1 to `largest` for which `m` times the divisor is
/// principal.
pub fn order_modulo(
    curve: &FunctionField<PrimeField<'_>>,
    divisor: &DivisorPair<u64>,
    largest: usize,
) -> Result<Option<usize>> {
    let difference = curve.multiply_ideals(&divisor.zeros, &curve.invert_ideal(&divisor.poles)?)?;
    let mut multiple = difference.clone();
    for order in 1..=largest {
        curve.constants().run().check()?;
        if curve.function_regular_at_infinity(&multiple)?.is_some() {
            return Ok(Some(order));
        }
        if order < largest {
            multiple = curve.multiply_ideals(&multiple, &difference)?;
        }
    }
    Ok(None)
}
