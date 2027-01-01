//! Right factors of any order, by the method of Beke on systems.
//!
//! A monic right factor `G` of order `d` of an operator `L` of order `n` has
//! `d` independent solutions of `L`; the minors `W_S` of `d` rows of their
//! `n × d` Wronskian matrix solve the exterior power of the companion
//! system. The leading one is the Wronskian `exp(∫ w)` of `G`, with `w`
//! rational, and the others are rational multiples of it: the coefficient
//! of `Dʲ` is `(-1)^(d + j) W_{0…d without j}/W_{0…d-1}`. So every factor is
//! among the hyperexponential solutions of that system, and those that are
//! the minors of some `n × d` matrix, which Plücker's relations decide, are
//! the factors.
//!
//! No exponent is carried over by hand, and nothing depends on a cyclic
//! vector: [`crate::rational_system`] bounds the poles and degrees of the
//! minors themselves. That the candidate is a factor is checked by division.
//!
//! E. Beke, Die Irreducibilität der homogenen linearen
//! Differentialgleichungen, Math. Ann. 45 (1894), 278-294;
//! M. Bronstein, An improved algorithm for factoring linear ordinary
//! differential operators, ISSAC 1994, 336-340; S. P. Tsarev, An algorithm
//! for complete enumeration of all factorizations of a linear ordinary
//! differential operator, ISSAC 1996, 226-231; M. van Hoeij, Factorization
//! of differential operators with rational functions coefficients,
//! J. Symbolic Computation 24 (1997), 537-561.

use verin_kernel::Error;

use super::symmetric_power::{sort_sign, subsets};
use super::{InducedSystem, Operator, companion, divide_right, exterior_power};
use crate::field::{ConstantField, Field, Fraction, FunctionField, roots};
use crate::polynomial::{self, Polynomial};
use crate::rational_system::hyperexponential_solutions;

#[derive(Clone, Debug, PartialEq)]
pub enum RightFactor<E> {
    /// Monic.
    Found(Operator<E>),
    /// There is none with coefficients over the field of constants.
    None,
    /// A limit was passed, or the minors form a space of more than two
    /// dimensions in which none was found.
    Open,
}

type Minors<E> = Vec<Polynomial<E>>;
/// Vectors of minors, and whether there are no others.
type Decomposable<E> = (Vec<Minors<E>>, bool);

/// A right factor of order `order` of `operator`.
pub fn right_factor<K: ConstantField>(
    f: &FunctionField<'_, K>,
    operator: &Operator<K::Element>,
    order: usize,
) -> Result<RightFactor<K::Element>, Error> {
    if order == 0 || order >= operator.order() {
        return Err(crate::internal(
            "a proper factor has a smaller, positive order",
        ));
    }
    let matrix = companion(f, operator)?;
    let Some(system) = exterior_power(f, &matrix, order)? else {
        return Ok(RightFactor::Open);
    };
    let found = hyperexponential_solutions(f, &system.matrix)?;
    let mut complete = found.complete;
    for space in &found.spaces {
        let (candidates, all) = decomposable(f, &system, operator.order(), order, &space.vectors)?;
        complete &= all;
        for minors in candidates {
            if let Some(factor) = from_minors(f, &system, order, &minors)?
                && divide_right(f, operator, &factor)?.1.is_zero()
            {
                return Ok(RightFactor::Found(factor));
            }
        }
    }
    Ok(if complete {
        RightFactor::None
    } else {
        RightFactor::Open
    })
}

/// The monic operator with these minors, or `None` when the Wronskian is
/// zero.
fn from_minors<K: Field>(
    f: &FunctionField<'_, K>,
    system: &InducedSystem<K::Element>,
    order: usize,
    minors: &[Polynomial<K::Element>],
) -> Result<Option<Operator<K::Element>>, Error> {
    let k = f.constants;
    let minor = |label: &[usize]| {
        system
            .position(label)
            .and_then(|index| minors.get(index))
            .ok_or_else(|| crate::internal("a minor is missing"))
    };
    let leading: Vec<usize> = (0..order).collect();
    let wronskian = minor(&leading)?;
    if wronskian.is_zero() {
        return Ok(None);
    }
    let mut coefficients: Vec<Fraction<K::Element>> = Vec::with_capacity(order + 1);
    for left_out in 0..order {
        let label: Vec<usize> = (0..=order).filter(|row| *row != left_out).collect();
        let value = minor(&label)?;
        let value = if (order + left_out) % 2 == 1 {
            polynomial::negate(k, value)?
        } else {
            value.clone()
        };
        coefficients.push(f.fraction(&value, wronskian)?);
    }
    coefficients.push(f.one());
    Ok(Some(Operator::new(f, coefficients)))
}

/// Vectors in the span of `basis` over the constants that are the minors of
/// a matrix, one of them if there are any, and whether the absence of
/// others is proved when none is returned.
fn decomposable<K: ConstantField>(
    f: &FunctionField<'_, K>,
    system: &InducedSystem<K::Element>,
    size: usize,
    order: usize,
    basis: &[Minors<K::Element>],
) -> Result<Decomposable<K::Element>, Error> {
    let k = f.constants;
    // Every vector with size - 1 rows, or with one, is one of minors.
    if order == 1 || order + 1 == size {
        return Ok((basis.to_vec(), true));
    }
    if let [only] = basis {
        return Ok((vec![only.clone()], true));
    }
    let relations = plucker_relations(system, size, order);
    let mut candidates = Vec::new();
    for (index, a) in basis.iter().enumerate() {
        for b in &basis[index + 1..] {
            f.check()?;
            // The relations at c a + b are quadratic in c; they all vanish
            // where the greatest common divisor does.
            let mut common: Polynomial<K::Element> = Polynomial::zero();
            let mut at_a = true;
            for relation in &relations {
                let square = evaluated(k, relation, a, a)?;
                at_a &= square.is_zero();
                let mixed = polynomial::add(
                    k,
                    &evaluated(k, relation, a, b)?,
                    &evaluated(k, relation, b, a)?,
                )?;
                let rest = evaluated(k, relation, b, b)?;
                let length = [&square, &mixed, &rest]
                    .iter()
                    .map(|p| p.coefficients().len())
                    .max()
                    .unwrap_or(0);
                for power in 0..length {
                    let quadratic = Polynomial::new(
                        k,
                        vec![
                            rest.coefficient(k, power),
                            mixed.coefficient(k, power),
                            square.coefficient(k, power),
                        ],
                    );
                    common = polynomial::gcd(k, &common, &quadratic)?;
                }
            }
            if at_a {
                candidates.push(a.clone());
            }
            if common.is_zero() {
                // All of them.
                candidates.push(b.clone());
                continue;
            }
            for c in roots(k, &common)?.0 {
                let sum = a
                    .iter()
                    .zip(b)
                    .map(|(p, q)| polynomial::add(k, &polynomial::scale(k, p, &c)?, q))
                    .collect::<Result<Vec<_>, _>>()?;
                candidates.push(sum);
            }
        }
    }
    // Two dimensions are one pair, and nothing is left out.
    Ok((candidates, basis.len() <= 2))
}

/// `Σ ± W_S W_T`, by the positions of `S` and `T` and whether the sign is
/// negative.
type Relation = Vec<(usize, usize, bool)>;

/// For every `d - 1` rows `I` and `d + 1` rows `J` the relation
/// `Σ_{j ∈ J} ± W_{I ∪ j} W_{J \ j} = 0`. Together they hold exactly for the
/// minors of a matrix.
///
/// W. Fulton, Young Tableaux, 1997, section 9.1.
fn plucker_relations<E>(system: &InducedSystem<E>, size: usize, order: usize) -> Vec<Relation> {
    let mut relations = Vec::new();
    for small in subsets(size, order - 1) {
        for large in subsets(size, order + 1) {
            let mut relation = Vec::new();
            for (place, &row) in large.iter().enumerate() {
                if small.contains(&row) {
                    continue;
                }
                let mut first = small.clone();
                first.push(row);
                let odd = sort_sign(&mut first);
                let second: Vec<usize> = large.iter().copied().filter(|r| *r != row).collect();
                if let (Some(first), Some(second)) =
                    (system.position(&first), system.position(&second))
                {
                    relation.push((first, second, odd != (place % 2 == 1)));
                }
            }
            if !relation.is_empty() {
                relations.push(relation);
            }
        }
    }
    relations
}

fn evaluated<K: Field>(
    k: &K,
    relation: &[(usize, usize, bool)],
    a: &[Polynomial<K::Element>],
    b: &[Polynomial<K::Element>],
) -> Result<Polynomial<K::Element>, Error> {
    let mut sum = Polynomial::zero();
    for &(first, second, negative) in relation {
        let product = polynomial::multiply(k, &a[first], &b[second])?;
        sum = if negative {
            polynomial::subtract(k, &sum, &product)?
        } else {
            polynomial::add(k, &sum, &product)?
        };
    }
    Ok(sum)
}
