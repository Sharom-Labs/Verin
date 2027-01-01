//! Solutions of a homogeneous recurrence whose quotient `y(n+1)/y(n)` is a
//! rational function.
//!
//! Petkovšek's algorithm Hyper: the quotient is
//! `t A(n)/B(n) · C(n+1)/C(n)` with monic `A`, `B`, and `C`, where `A(n)`
//! divides `a₀(n)` and `B(n)` divides `aᵣ(n-r+1)`. For each such pair the
//! leading coefficients give an equation for `t`, and `C` is a polynomial
//! solution of a recurrence. Once one solution is found, all the others
//! that differ from it by a rational factor come from the rational
//! solutions of one twisted recurrence, so every class is found whole.
//!
//! M. Petkovšek, Hypergeometric solutions of linear recurrences with
//! polynomial coefficients, J. Symbolic Computation 14 (1992), 243-264;
//! M. Petkovšek, H. S. Wilf, D. Zeilberger, A = B, 1996, chapter 8.

use verin_kernel::Error;

use super::polynomial_solutions::polynomial_solutions;
use super::rational_solutions::rational_solutions;
use super::{ORDER, Recurrence};
use crate::Limit;
use crate::field::{ConstantField, ExtensionField, Field, FunctionField};
use crate::polynomial::{self, Polynomial};
use crate::sequence::{Term, lift};
use crate::shift::{distance, is_shift_quotient, shift};

/// The most pairs of factors that are tried.
pub const CANDIDATES: usize = 1 << 12;

/// The solutions that differ from one another by rational factors:
/// `u(n) Π t A(j)/B(j)` for each `u` and each root `t` of the modulus.
#[derive(Clone, Debug)]
pub struct Class<E> {
    pub modulus: Polynomial<E>,
    pub numerator: Polynomial<E>,
    pub denominator: Polynomial<E>,
    /// Linearly independent over `K(t)`.
    pub multipliers: Vec<crate::sequence::Multiplier<E>>,
}

#[derive(Clone, Debug)]
pub struct HypergeometricSolutions<E> {
    pub classes: Vec<Class<E>>,
    /// Without one, every hypergeometric solution is a linear combination
    /// of solutions in one class, even with quotients over the algebraic
    /// closure of the constants.
    pub limit: Option<Limit>,
}

impl<E: Clone + PartialEq + std::fmt::Debug> HypergeometricSolutions<E> {
    /// The dimension of the span of the solutions.
    pub fn dimension(&self) -> usize {
        self.classes
            .iter()
            .map(|class| class.modulus.degree_or_zero() * class.multipliers.len())
            .sum()
    }

    /// A basis over the constants: `t^l u` for each multiplier `u`.
    pub fn basis<K: ConstantField<Element = E>>(&self, k: &K) -> Result<Vec<Term<E>>, Error> {
        let mut found = Vec::new();
        for class in &self.classes {
            let extension = ExtensionField::new(k, &class.modulus)?;
            let functions = FunctionField::new(&extension);
            let t = extension.generator()?;
            for multiplier in &class.multipliers {
                let mut multiplier = multiplier.clone();
                for power in 0..class.modulus.degree_or_zero() {
                    if power > 0 {
                        multiplier = functions.scale(&multiplier, &t)?;
                    }
                    found.push(Term {
                        modulus: class.modulus.clone(),
                        numerator: class.numerator.clone(),
                        denominator: class.denominator.clone(),
                        multiplier: multiplier.clone(),
                    });
                }
            }
        }
        Ok(found)
    }
}

/// The monic divisors of a polynomial with these factors, or `None` above
/// `CANDIDATES`.
fn divisors<K: ConstantField>(
    k: &K,
    factors: &[(Polynomial<K::Element>, usize)],
) -> Result<Option<Vec<Polynomial<K::Element>>>, Error> {
    let mut found = vec![Polynomial::constant(k, k.one())];
    for (factor, multiplicity) in factors {
        let size = found.len().saturating_mul(multiplicity + 1);
        if size > CANDIDATES {
            return Ok(None);
        }
        let mut next = found.clone();
        let mut layer = found;
        for _ in 0..*multiplicity {
            for divisor in &mut layer {
                *divisor = polynomial::multiply(k, divisor, factor)?;
            }
            next.extend(layer.iter().cloned());
        }
        found = next;
    }
    Ok(Some(found))
}

/// Whether `A(n)` and `B(n+h)` have a common factor for an `h ≥ 0`. Such a
/// pair can be left out: the quotient has a form without one.
#[allow(clippy::type_complexity)]
fn overlaps<K: ConstantField>(
    k: &K,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
    close: &[(Polynomial<K::Element>, Polynomial<K::Element>)],
) -> Result<bool, Error> {
    for (p, q) in close {
        if polynomial::valuation(k, a, p)?.0 > 0 && polynomial::valuation(k, b, q)?.0 > 0 {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Every hypergeometric solution of the homogeneous recurrence, as far as
/// `limit` does not say otherwise.
pub fn hypergeometric_solutions<K: ConstantField>(
    k: &K,
    recurrence: &Recurrence<K::Element>,
) -> Result<HypergeometricSolutions<K::Element>, Error> {
    let (recurrence, _) = recurrence.without_low_zeros(k)?;
    let order = recurrence.order();
    let mut found = HypergeometricSolutions {
        classes: Vec::new(),
        limit: k.is_generic().then_some(Limit::Parameters),
    };
    if order == 0 {
        return Ok(found);
    }
    if order > ORDER {
        found.limit = Some(Limit::Order);
        return Ok(found);
    }
    let coefficients = recurrence.coefficients();
    let first = k.factor(&coefficients[0])?;
    let last = k.factor(&shift(k, recurrence.leading(), 1 - order as i64)?)?;
    if first
        .iter()
        .chain(&last)
        .any(|(factor, _)| factor.degree_or_zero() > 1)
    {
        found.limit = Some(Limit::Factors);
    }
    let (Some(numerators), Some(denominators)) = (divisors(k, &first)?, divisors(k, &last)?) else {
        found.limit = Some(Limit::Candidates);
        return Ok(found);
    };
    if numerators.len().saturating_mul(denominators.len()) > CANDIDATES {
        found.limit = Some(Limit::Candidates);
        return Ok(found);
    }
    let mut close = Vec::new();
    for (p, _) in &first {
        for (q, _) in &last {
            if distance(k, p, q)?.is_some_and(|h| h >= 0) {
                close.push((p.clone(), q.clone()));
            }
        }
    }
    for a in &numerators {
        for b in &denominators {
            k.check()?;
            if overlaps(k, a, b, &close)? {
                continue;
            }
            solutions_with(k, &recurrence, a, b, &mut found)?;
            if found.dimension() >= order {
                // The solutions of different classes are linearly
                // independent, and there are no more than the order. For
                // special parameters they can become dependent.
                found.limit = k.is_generic().then_some(Limit::Parameters);
                return Ok(found);
            }
        }
    }
    Ok(found)
}

/// Adds the classes with a solution whose quotient has this `A` and `B`.
fn solutions_with<K: ConstantField>(
    k: &K,
    recurrence: &Recurrence<K::Element>,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
    found: &mut HypergeometricSolutions<K::Element>,
) -> Result<(), Error> {
    let order = recurrence.order();
    // Pᵢ = aᵢ(n) A(n)⋯A(n+i-1) B(n+i)⋯B(n+r-1)
    let one = Polynomial::constant(k, k.one());
    let mut above = vec![one.clone()];
    let mut below = vec![one];
    for j in 0..order {
        let next = polynomial::multiply(k, &above[j], &shift(k, a, j as i64)?)?;
        above.push(next);
        let next = polynomial::multiply(k, &below[j], &shift(k, b, (order - 1 - j) as i64)?)?;
        below.push(next);
    }
    let mut parts = Vec::with_capacity(order + 1);
    for (i, coefficient) in recurrence.coefficients().iter().enumerate() {
        let part = polynomial::multiply(k, coefficient, &above[i])?;
        parts.push(polynomial::multiply(k, &part, &below[order - i])?);
    }
    let degree = parts
        .iter()
        .map(Polynomial::degree_or_zero)
        .max()
        .unwrap_or(0);
    let leading = Polynomial::new(
        k,
        parts
            .iter()
            .map(|part| part.coefficient(k, degree))
            .collect(),
    );
    for (modulus, _) in k.factor(&leading)? {
        if modulus.degree() == Some(1) && k.is_zero(&modulus.coefficient(k, 0)) {
            continue;
        }
        // A class found before is already whole.
        let mut known = false;
        for class in found
            .classes
            .iter()
            .filter(|class| class.modulus == modulus)
        {
            let quotient = FunctionField::new(k).fraction(
                &polynomial::multiply(k, a, &class.denominator)?,
                &polynomial::multiply(k, b, &class.numerator)?,
            )?;
            if is_shift_quotient(k, &quotient)? {
                known = true;
                break;
            }
        }
        if known {
            continue;
        }
        let extension = ExtensionField::new(k, &modulus)?;
        let t = extension.generator()?;
        let mut power = extension.one();
        let mut inner = Vec::with_capacity(order + 1);
        for (index, part) in parts.iter().enumerate() {
            if index > 0 {
                power = extension.multiply(&power, &t)?;
            }
            inner.push(polynomial::scale(
                &extension,
                &lift(k, &extension, part)?,
                &power,
            )?);
        }
        let solutions = polynomial_solutions(&extension, &inner, &[])?;
        if solutions.truncated {
            found.limit = Some(Limit::Degree);
        }
        if solutions.basis.is_empty() {
            continue;
        }
        // All rational u for which u Π t A/B is a solution.
        let functions = FunctionField::new(&extension);
        let every = rational_solutions(&functions, &inner, &[])?;
        if every.truncated {
            found.limit = Some(Limit::Degree);
        }
        let mut multipliers: Vec<_> = every.basis.into_iter().map(|(u, _)| u).collect();
        if multipliers.is_empty() {
            multipliers = solutions
                .basis
                .into_iter()
                .map(|(c, _)| functions.polynomial(&c))
                .collect();
        }
        found.classes.push(Class {
            modulus,
            numerator: a.clone(),
            denominator: b.clone(),
            multipliers,
        });
    }
    Ok(())
}
