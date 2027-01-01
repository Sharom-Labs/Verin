//! Every hypergeometric solution, also where the outer coefficients do not
//! split into linear factors.
//!
//! By the [local types](super::local_types), the quotient `y(n+1)/y(n)` is
//! `c Π q(n)^g · u(n+1)/u(n)` with one factor `q` for each class of
//! singularities, `g` between the bounds of the class, `Σ g deg q = v`, and
//! `d - Σ g q'` an integer, where `q'` is the second coefficient of `q`.
//! For each choice that is left, all rational `u` come from one recurrence.
//!
//! Over the algebraic closure the roots of one irreducible `q` are classes
//! of their own. Where the bounds of `q` agree, all its roots have the same
//! exponent, and nothing is lost by taking them together. Otherwise the
//! search is made once more over a field in which `q` splits, if adjoining
//! one root gives such a field.

use verin_kernel::Error;

use super::Recurrence;
use super::hypergeometric::{CANDIDATES, Class, HypergeometricSolutions};
use super::local_types::{LocalType, at_infinity, local_types};
use super::rational_solutions::rational_solutions;
use super::{ORDER, check};
use crate::Limit;
use crate::field::{ConstantField, ExtensionField, Field, FunctionField};
use crate::polynomial::{self, Polynomial};
use crate::sequence::{Sequence, lift};

/// The solutions over the constants, and over a larger field where that has
/// more.
#[derive(Clone, Debug)]
pub struct CompleteSolutions<E> {
    /// Without a limit, these are all, over the algebraic closure too.
    pub solutions: HypergeometricSolutions<E>,
    pub wider: Option<WiderSolutions<E>>,
}

/// All solutions over `K(t)` for the root `t` of `modulus`.
#[derive(Clone, Debug)]
pub struct WiderSolutions<E> {
    pub modulus: Polynomial<E>,
    pub solutions: HypergeometricSolutions<Polynomial<E>>,
}

pub fn complete_solutions<K: ConstantField>(
    k: &K,
    recurrence: &Recurrence<K::Element>,
) -> Result<CompleteSolutions<K::Element>, Error> {
    let (recurrence, _) = recurrence.without_low_zeros(k)?;
    let (mut solutions, types) = search(k, &recurrence)?;
    let open: Vec<&LocalType<K::Element>> = types
        .iter()
        .filter(|class| class.factor.degree_or_zero() > 1 && class.low < class.high)
        .collect();
    let mut wider = None;
    if !open.is_empty()
        && solutions
            .limit
            .is_none_or(|limit| limit == Limit::Parameters)
    {
        let before = solutions.limit;
        if solutions.dimension() < recurrence.order() {
            solutions.limit = Some(Limit::Factors);
            for class in &open {
                let extension = ExtensionField::new(k, &class.factor)?;
                if !splits_all(k, &extension, &open)? {
                    continue;
                }
                let lifted = Recurrence::new(
                    recurrence
                        .coefficients()
                        .iter()
                        .map(|a| lift(k, &extension, a))
                        .collect::<Result<Vec<_>, _>>()?,
                )?;
                let (more, _) = search(&extension, &lifted)?;
                if more.limit == before && more.dimension() == solutions.dimension() {
                    // The same solutions, so those over K are all.
                    solutions.limit = before;
                } else if more.dimension() > solutions.dimension() {
                    wider = Some(WiderSolutions {
                        modulus: class.factor.clone(),
                        solutions: more,
                    });
                }
                break;
            }
        }
    }
    Ok(CompleteSolutions { solutions, wider })
}

/// Whether the field contains every root of the factors.
fn splits_all<K: ConstantField>(
    k: &K,
    extension: &ExtensionField<'_, K>,
    classes: &[&LocalType<K::Element>],
) -> Result<bool, Error> {
    for class in classes {
        let factors = extension.factor(&lift(k, extension, &class.factor)?)?;
        if factors.iter().any(|(q, _)| q.degree_or_zero() > 1) {
            return Ok(false);
        }
    }
    Ok(true)
}

type Found<E> = (HypergeometricSolutions<E>, Vec<LocalType<E>>);

/// All solutions whose quotient has the same exponent at the roots of each
/// irreducible factor over `K`. `a₀` is not zero.
fn search<K: ConstantField>(
    k: &K,
    recurrence: &Recurrence<K::Element>,
) -> Result<Found<K::Element>, Error> {
    let order = recurrence.order();
    let mut found = HypergeometricSolutions {
        classes: Vec::new(),
        limit: k.is_generic().then_some(Limit::Parameters),
    };
    if order == 0 {
        return Ok((found, Vec::new()));
    }
    if order > ORDER {
        found.limit = Some(Limit::Order);
        return Ok((found, Vec::new()));
    }
    let Some(types) = local_types(k, recurrence)? else {
        found.limit = Some(Limit::Window);
        return Ok((found, Vec::new()));
    };
    let Some(choices) = exponents(&types) else {
        found.limit = Some(Limit::Candidates);
        return Ok((found, types));
    };
    for end in at_infinity(k, recurrence)? {
        let extension = ExtensionField::new(k, &end.modulus)?;
        let functions = FunctionField::new(&extension);
        for choice in &choices {
            k.check()?;
            let mut power = 0;
            let mut second = k.zero();
            for (class, g) in types.iter().zip(choice) {
                let degree = class.factor.degree_or_zero();
                power += g * degree as i64;
                let own = class.factor.coefficient(k, degree - 1);
                second = k.add(&second, &k.multiply(&own, &k.integer(*g)?)?)?;
            }
            if power != end.power {
                continue;
            }
            if let Some(next) = &end.next {
                let rest = extension.subtract(next, &extension.embed(&second))?;
                if extension.integer_value(&rest).is_none() {
                    continue;
                }
            }
            let one = Polynomial::constant(k, k.one());
            let (mut numerator, mut denominator) = (one.clone(), one);
            for (class, g) in types.iter().zip(choice) {
                let side = if *g > 0 {
                    &mut numerator
                } else {
                    &mut denominator
                };
                for _ in 0..g.abs() {
                    *side = polynomial::multiply(k, side, &class.factor)?;
                }
            }
            let ratio = functions.scale(
                &functions.fraction(
                    &lift(k, &extension, &numerator)?,
                    &lift(k, &extension, &denominator)?,
                )?,
                &extension.generator()?,
            )?;
            let lifted = Recurrence::new(
                recurrence
                    .coefficients()
                    .iter()
                    .map(|a| lift(k, &extension, a))
                    .collect::<Result<Vec<_>, _>>()?,
            )?;
            let (twisted, _) = lifted.twisted(&functions, &ratio)?;
            let every = rational_solutions(&functions, twisted.coefficients(), &[])?;
            if every.truncated {
                found.limit = Some(Limit::Degree);
            }
            if every.basis.is_empty() {
                continue;
            }
            found.classes.push(Class {
                modulus: end.modulus.clone(),
                numerator,
                denominator,
                multipliers: every.basis.into_iter().map(|(u, _)| u).collect(),
            });
        }
    }
    for term in found.basis(k)? {
        let from = term
            .singular_indices(k)?
            .last()
            .map_or(0, |index| index.saturating_add(1));
        let zero = Sequence {
            from,
            terms: Vec::new(),
        };
        let alone = Sequence {
            from,
            terms: vec![term],
        };
        if !check::satisfies(k, recurrence, &zero, &alone)? {
            return Err(crate::internal("a hypergeometric solution fails its check"));
        }
    }
    if found.dimension() == order {
        // A full basis, which special parameters can make dependent.
        found.limit = k.is_generic().then_some(Limit::Parameters);
    }
    Ok((found, types))
}

/// All choices of one exponent for each class, or `None` for too many.
fn exponents<E>(types: &[LocalType<E>]) -> Option<Vec<Vec<i64>>> {
    let mut found = vec![Vec::new()];
    for class in types {
        let width = usize::try_from(class.high - class.low + 1).unwrap_or(0);
        if found.len().saturating_mul(width) > CANDIDATES {
            return None;
        }
        found = found
            .iter()
            .flat_map(|choice: &Vec<i64>| {
                (class.low..=class.high).map(|g| {
                    let mut longer = choice.clone();
                    longer.push(g);
                    longer
                })
            })
            .collect();
    }
    Some(found)
}
