//! Recurrences of order one, `a₁(n) y(n+1) + a₀(n) y(n) = g(n)`: with
//! `P(n) = Π_{j=m}^{n-1} -a₀(j)/a₁(j)`,
//!
//! `y(n) = P(n) (y(m) + Σ_{j=m}^{n-1} g(j)/(a₁(j) P(j+1)))`.
//!
//! This is the solution from every index `m` on after which neither
//! coefficient vanishes. The sum is taken in a tower of sums and products,
//! so it is in closed form whenever there is one in terms of them.

use verin_kernel::Error;

use super::Recurrence;
use crate::difference_field::{Element, ProductError, Tower};
use crate::field::{ConstantField, ExtensionField, Field, integer_roots};
use crate::polynomial;
use crate::sequence::{Sequence, Term};

/// The smallest index from `from` on after which neither coefficient
/// vanishes at an integer.
pub fn first_regular_index<K: ConstantField>(
    k: &K,
    recurrence: &Recurrence<K::Element>,
    from: i64,
) -> Result<i64, Error> {
    let mut start = from;
    for a in recurrence.coefficients() {
        if a.is_zero() {
            continue;
        }
        if let Some(last) = integer_roots(k, a)?.last() {
            start = start.max(last.saturating_add(1));
        }
    }
    Ok(start)
}

/// A term as an element of a tower that starts at the same index, when its
/// scale is in the field of constants.
#[allow(clippy::type_complexity)]
pub fn term_in_tower<K: ConstantField>(
    tower: &mut Tower<'_, K>,
    term: &Term<K::Element>,
) -> Result<Option<Result<Element<K::Element>, ProductError>>, Error> {
    let f = tower.functions;
    let k = f.constants;
    if term.modulus.degree() != Some(1) {
        return Ok(None);
    }
    let scale = k.negate(&term.modulus.coefficient(k, 0))?;
    let ratio = f.scale(&f.fraction(&term.numerator, &term.denominator)?, &scale)?;
    // Over an extension of degree one every element is a constant.
    let extension = ExtensionField::new(k, &term.modulus)?;
    let down = |p| polynomial::map(&extension, k, p, |c| Ok(c.coefficient(k, 0)));
    let numerator = down(&term.multiplier.numerator)?;
    let denominator = down(&term.multiplier.denominator)?;
    let multiplier = f.fraction(&numerator, &denominator)?;
    Ok(Some(match tower.adjoin_product(&ratio)? {
        Ok(product) => Ok(product.multiply(f, &tower.rational(multiplier))?),
        Err(error) => Err(error),
    }))
}

/// The solution with `y(tower.from) = initial`, or `None` when a product
/// cannot be written in the tower or the recurrence is singular at or after
/// its start. The answer is checked in the recurrence.
pub fn solve_first_order<K: ConstantField>(
    tower: &mut Tower<'_, K>,
    recurrence: &Recurrence<K::Element>,
    right: &Sequence<K::Element>,
    initial: &K::Element,
) -> Result<Option<Element<K::Element>>, Error> {
    let f = tower.functions;
    let k = f.constants;
    let [a0, a1] = recurrence.coefficients() else {
        return Ok(None);
    };
    if a0.is_zero()
        || right.from > tower.from
        || first_regular_index(k, recurrence, tower.from)? != tower.from
    {
        return Ok(None);
    }
    let right = right.starting_at(k, tower.from)?;
    let ratio = f.negate(&f.fraction(a0, a1)?)?;
    let Ok(product) = tower.adjoin_product(&ratio)? else {
        return Ok(None);
    };
    let mut total = Element::zero();
    for term in &right.terms {
        let Some(Ok(part)) = term_in_tower(tower, term)? else {
            return Ok(None);
        };
        total = total.add(f, &part)?;
    }
    // g(j)/(a₁(j) P(j+1)), with P(j+1) = P(j) ρ(j).
    let Some(inverse) = product.inverse(f)? else {
        return Ok(None);
    };
    let scale = f.inverse(&f.multiply(&f.polynomial(a1), &ratio)?)?;
    let summand = total
        .multiply(f, &inverse)?
        .multiply(f, &tower.rational(scale))?;
    if !tower.is_defined(&summand)? {
        return Ok(None);
    }
    let sum = tower.adjoin_sum(&summand)?;
    let constant = tower.rational(f.constant(initial));
    let solution = product.multiply(f, &sum.add(f, &constant)?)?;

    // The check: the recurrence in the tower, and the first value.
    let leading = tower.rational(f.polynomial(a1));
    let lower = tower.rational(f.polynomial(a0));
    let image = tower
        .shift(&solution)?
        .multiply(f, &leading)?
        .add(f, &solution.multiply(f, &lower)?)?;
    if image != total || tower.initial_value(&solution)? != *initial {
        return Err(crate::internal(
            "the solution of a recurrence of order one fails its check",
        ));
    }
    Ok(Some(solution))
}
