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
//!
//! The same holds over `ℚ(a, b, …)` with letters, where a place is a prime
//! with a value for each letter; `reduction.rs` has the argument. It is a
//! statement about the letters. A class that is not torsion over `ℚ(a)` can
//! become torsion for some values of `a`, for infinitely many algebraic
//! ones as a rule (Silverman 1983 bounds their height when the Jacobian
//! variety has no constant part; Masser and Zannier 2010 treat two classes
//! at once), and nothing here computes them.

mod class;
mod lifting;
mod reduction;

use crate::error::{Error, Result};
use crate::field::{AlgebraicExtension, BaseField, Field, PrimeField};
use crate::function_field::{Element, FunctionField};
use crate::ideal::Ideal;
use crate::outcome::{IncompleteReason, Limits, OrderModulo, Place, TorsionEvidence};
use crate::polynomial::Polynomial;

use lifting::{Lifted, lifted_function};

pub use class::Class;
pub(crate) use lifting::rational_reconstruction;
pub use reduction::{GoodReductions, ReducedCurve};

/// Places with the same order before the multiple is tested over `L`, which
/// costs more than all of them.
const AGREEING_PLACES: usize = 4;

/// The divisor `zeros − poles`, both parts ideals of `O`, of degree 0.
#[derive(Clone, Debug)]
pub struct DivisorPair<E> {
    pub zeros: Ideal<E>,
    pub poles: Ideal<E>,
}

/// How the function of a principal multiple is found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Construction {
    /// From its images modulo primes where that is possible. The function
    /// is a candidate until [`crate::residues::is_without_poles`] or
    /// [`crate::verify`] has confirmed it.
    Modular,
    /// From the ideal over `L`: proved, and much slower.
    Exact,
}

pub enum Torsion<E> {
    /// `order · (zeros − poles)` is the divisor of `function`.
    Principal {
        order: usize,
        function: Element<Polynomial<E>>,
    },
    NotTorsion(TorsionEvidence),
    Incomplete(IncompleteReason),
}

/// Decides whether the class of `divisor` is torsion. `curve` is over the
/// base and `extended` is the same field over an extension of it.
pub fn torsion<K: BaseField>(
    curve: &FunctionField<K>,
    extended: &FunctionField<AlgebraicExtension<K>>,
    divisor: &DivisorPair<Polynomial<K::Element>>,
    construction: Construction,
    limits: &Limits,
) -> Result<Torsion<K::Element>> {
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
    let largest = limits.torsion_order;
    let mut first: Option<OrderModulo> = None;
    let mut agreeing = 0;
    let mut too_large: Option<Place> = None;
    for reduced in GoodReductions::new(curve, extended.constants(), limits.prime)? {
        let reduced = reduced?;
        let Some(pair) = reduced.divisor(divisor)? else {
            continue;
        };
        let bound = first.as_ref().map_or(largest, |found| found.order);
        let order = order_modulo(&reduced.curve, &pair, bound)?;
        match (&first, order) {
            (None, None) => {
                // A smaller order at one more place would show that the
                // class is not torsion.
                if too_large.is_some() {
                    break;
                }
                too_large = Some(reduced.place);
            }
            (None, Some(order)) => {
                let found = OrderModulo {
                    place: reduced.place,
                    order,
                };
                // The order at the earlier place is above `largest`.
                if let Some(second) = too_large {
                    return Ok(Torsion::NotTorsion(TorsionEvidence::DifferentOrders {
                        first: found,
                        second,
                        second_order: None,
                    }));
                }
                first = Some(found);
                agreeing = 1;
            }
            (Some(found), order) => {
                if order != Some(found.order) {
                    return Ok(Torsion::NotTorsion(TorsionEvidence::DifferentOrders {
                        first: found.clone(),
                        second: reduced.place,
                        second_order: order,
                    }));
                }
                agreeing += 1;
                if agreeing >= AGREEING_PLACES {
                    break;
                }
            }
        }
    }
    let Some(first) = first else {
        return Ok(Torsion::Incomplete(match too_large {
            Some(place) => IncompleteReason::TorsionOrder {
                place,
                limit: largest,
            },
            None => IncompleteReason::GoodPrimes {
                limit: limits.prime,
            },
        }));
    };
    let order = first.order;
    // Everything above costs the same for every order. The function does
    // not: it has this many zeros.
    let needed = degree.saturating_mul(order);
    if needed > limits.divisor_degree {
        return Ok(Torsion::Incomplete(IncompleteReason::DivisorDegree {
            needed,
            limit: limits.divisor_degree,
        }));
    }
    if construction == Construction::Modular {
        match lifted_function(curve, extended, divisor, order)? {
            Lifted::Candidate(function) => return Ok(Torsion::Principal { order, function }),
            // Principal over L would be principal at every good place.
            Lifted::NotPrincipal(second) => {
                return Ok(Torsion::NotTorsion(TorsionEvidence::DifferentOrders {
                    first,
                    second,
                    second_order: None,
                }));
            }
            Lifted::Nothing => {}
        }
    }
    let multiple = i64::try_from(order).map_err(|_| Error::Internal("an order overflowed"))?;
    let class = extended.class_of(divisor)?;
    if !extended.is_zero_class(&extended.multiple_of_class(&class, multiple)?)? {
        return Ok(Torsion::NotTorsion(TorsionEvidence::MultipleNotPrincipal {
            first,
        }));
    }
    let difference =
        extended.multiply_ideals(&divisor.zeros, &extended.invert_ideal(&divisor.poles)?)?;
    let multiple = extended.power_of_ideal(&difference, order)?;
    let function = extended
        .function_regular_at_infinity(&multiple)?
        .ok_or(Error::Internal("a class is zero and has no function"))?;
    Ok(Torsion::Principal { order, function })
}

/// The least `m` from 1 to `largest` for which `m` times the divisor is
/// principal.
///
/// Each step adds the class once, and changes the sign: after `m` of them
/// the class at hand is `(−1)^(m−1) m` times the first one.
pub fn order_modulo(
    curve: &FunctionField<PrimeField<'_>>,
    divisor: &DivisorPair<u64>,
    largest: usize,
) -> Result<Option<usize>> {
    let class = curve.class_of(divisor)?;
    let opposite = curve.negated_sum(&class, &curve.zero_class())?;
    let mut multiple = class.clone();
    for order in 1..=largest {
        curve.constants().run().check()?;
        if curve.is_zero_class(&multiple)? {
            return Ok(Some(order));
        }
        if order < largest {
            let next = if order % 2 == 1 { &class } else { &opposite };
            multiple = curve.negated_sum(&multiple, next)?;
        }
    }
    Ok(None)
}
