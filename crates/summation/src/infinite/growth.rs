//! The growth of sequences in exact terms.
//!
//! When `t(n+1)/t(n) = c nᵈ (1 + A/n + O(1/n²))` and no term vanishes,
//! `t(n)` is asymptotically `C (n!)ᵈ cⁿ n^(A')` with `C ≠ 0`, where
//! `A' = A` for `d = 0`: the quotient of both sides is a convergent
//! infinite product (K. Knopp, Theory and Application of Infinite Series,
//! 2nd edition, 1951, section 30).

use std::cmp::Ordering;

use verin_kernel::{Error, Rational};

use crate::difference_field::{Element, Tower};
use crate::field::{ConstantField, Field, Fraction, FunctionField};

/// `c nᵈ (1 + A/n + O(1/n²))`, for a rational function that is not zero.
#[derive(Clone, Debug, PartialEq)]
pub struct Leading<E> {
    pub degree: i64,
    pub scale: E,
    pub next: E,
}

pub fn leading<K: Field>(
    f: &FunctionField<'_, K>,
    a: &Fraction<K::Element>,
) -> Result<Leading<K::Element>, Error> {
    let k = f.constants;
    let (Some(above), Some(below)) = (a.numerator.degree(), a.denominator.degree()) else {
        return Err(crate::internal("zero has no leading term"));
    };
    let scale = a.numerator.leading_coefficient(k);
    let second = |p: &crate::polynomial::Polynomial<K::Element>, degree: usize| {
        degree
            .checked_sub(1)
            .map_or_else(|| k.zero(), |power| p.coefficient(k, power))
    };
    let next = k.subtract(
        &k.divide(&second(&a.numerator, above), &scale)?,
        // The denominator is monic.
        &second(&a.denominator, below),
    )?;
    Ok(Leading {
        degree: above as i64 - below as i64,
        scale,
        next,
    })
}

/// An upper bound `C (n!)ᵈ bⁿ n^A (log n)^m` for the magnitude of a
/// sequence, with some constant `C`, for large `n`.
#[derive(Clone, Debug, PartialEq)]
pub struct Bound {
    pub factorial: i64,
    /// Positive.
    pub base: Rational,
    pub power: Rational,
    pub logarithm: u32,
}

impl Bound {
    pub fn constant() -> Self {
        Bound {
            factorial: 0,
            base: Rational::ONE,
            power: Rational::ZERO,
            logarithm: 0,
        }
    }

    /// Which bound is larger for large `n`.
    pub fn compare(&self, other: &Bound) -> Ordering {
        self.factorial
            .cmp(&other.factorial)
            .then_with(|| self.base.cmp(&other.base))
            .then_with(|| self.power.cmp(&other.power))
            .then_with(|| self.logarithm.cmp(&other.logarithm))
    }

    /// Whether the bound tends to zero.
    pub fn vanishes(&self) -> bool {
        self.factorial
            .cmp(&0)
            .then_with(|| self.base.cmp(&Rational::ONE))
            .then_with(|| self.power.cmp(&Rational::ZERO))
            == Ordering::Less
    }

    /// Whether the sum of the bound converges.
    pub fn is_summable(&self) -> bool {
        self.factorial
            .cmp(&0)
            .then_with(|| self.base.cmp(&Rational::ONE))
            .then_with(|| {
                self.power
                    .cmp(&Rational::from_integer(verin_kernel::Integer::from_i64(-1)))
            })
            == Ordering::Less
    }

    /// A bound for the partial sums of a sequence with this bound.
    fn summed<K: Field>(&self, k: &K) -> Result<Bound, Error> {
        if self.is_summable() {
            return Ok(Bound::constant());
        }
        let mut bound = self.clone();
        if self.factorial == 0 && self.base == Rational::ONE {
            bound.power = self.power.add(&Rational::ONE, k.ctx().run())?;
            if bound.power.is_zero() {
                bound.logarithm += 1;
            }
        }
        // Otherwise the terms grow at least geometrically, and the sum is
        // at most a constant times the last one.
        Ok(bound)
    }

    pub(super) fn multiply<K: Field>(
        &self,
        k: &K,
        other: &Bound,
        times: i64,
    ) -> Result<Bound, Error> {
        let run = k.ctx().run();
        let count = Rational::from_integer(verin_kernel::Integer::from_i64(times));
        Ok(Bound {
            factorial: self.factorial + other.factorial * times,
            base: self.base.multiply(&other.base.power(times, run)?, run)?,
            power: self.power.add(&other.power.multiply(&count, run)?, run)?,
            logarithm: self.logarithm.saturating_add(
                other
                    .logarithm
                    .saturating_mul(u32::try_from(times.max(0)).unwrap_or(u32::MAX)),
            ),
        })
    }
}

/// A bound for an element of a tower, or `None` where a constant is not a
/// rational number.
pub fn bound<K: ConstantField>(
    tower: &Tower<'_, K>,
    e: &Element<K::Element>,
) -> Result<Option<Bound>, Error> {
    let k = tower.functions.constants;
    let Some(products) = product_bounds(tower)? else {
        return Ok(None);
    };
    let mut sums = Vec::with_capacity(tower.sums().len());
    for difference in tower.sums() {
        let Some(bound) = bound_with(tower, difference, &products, &sums)? else {
            return Ok(None);
        };
        sums.push(bound.summed(k)?);
    }
    bound_with(tower, e, &products, &sums)
}

/// The exact growth of one product, or `None` when a constant is not a
/// rational number.
pub(super) fn product_growth<K: ConstantField>(
    tower: &Tower<'_, K>,
    index: usize,
) -> Result<Option<Bound>, Error> {
    Ok(product_bounds(tower)?.and_then(|bounds| bounds.get(index).cloned()))
}

/// Whether the partial sums of an adjoined sum are bounded because it
/// converges; `None` when that is not known.
pub(super) fn sum_is_bounded<K: ConstantField>(
    tower: &Tower<'_, K>,
    index: usize,
) -> Result<Option<bool>, Error> {
    let Some(difference) = tower.sums().get(index) else {
        return Ok(None);
    };
    Ok(bound(tower, difference)?
        .filter(Bound::is_summable)
        .map(|_| true))
}

/// Exact growth of the products, so that it holds for their inverses too.
fn product_bounds<K: ConstantField>(tower: &Tower<'_, K>) -> Result<Option<Vec<Bound>>, Error> {
    let k = tower.functions.constants;
    let mut found = Vec::with_capacity(tower.products().len());
    for ratio in tower.products() {
        let leading = leading(tower.functions, ratio)?;
        let (Some(scale), Some(power)) = (
            k.rational_value(&leading.scale),
            k.rational_value(&leading.next),
        ) else {
            return Ok(None);
        };
        // Π j = (n-1)! times a constant: with d ≠ 0 the exponent differs
        // from that of n!, which (n-1)! = n!/n corrects.
        let run = k.ctx().run();
        let shift = Rational::from_integer(verin_kernel::Integer::from_i64(leading.degree));
        found.push(Bound {
            factorial: leading.degree,
            base: scale.abs(),
            power: power.subtract(&shift, run)?,
            logarithm: 0,
        });
    }
    Ok(Some(found))
}

fn bound_with<K: ConstantField>(
    tower: &Tower<'_, K>,
    e: &Element<K::Element>,
    products: &[Bound],
    sums: &[Bound],
) -> Result<Option<Bound>, Error> {
    let f = tower.functions;
    let k = f.constants;
    let mut largest: Option<Bound> = None;
    for (key, coefficient) in e.terms() {
        k.check()?;
        let mut term = Bound::constant();
        term.power = Rational::from_integer(verin_kernel::Integer::from_i64(
            leading(f, coefficient)?.degree,
        ));
        for (factor, exponent) in products.iter().zip(&key.products) {
            term = term.multiply(k, factor, i64::from(*exponent))?;
        }
        for (factor, exponent) in sums.iter().zip(&key.sums) {
            term = term.multiply(k, factor, i64::from(*exponent))?;
        }
        largest = Some(match largest {
            Some(old) if old.compare(&term) != Ordering::Less => old,
            _ => term,
        });
    }
    // Zero is bounded by anything that vanishes.
    Ok(Some(largest.unwrap_or(Bound {
        factorial: -1,
        ..Bound::constant()
    })))
}
