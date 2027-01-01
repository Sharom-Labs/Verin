//! The exact leading term of an element of a tower, with its sign: what a
//! comparison needs to show that a sum diverges.
//!
//! A term is `C σ (n!)ᵈ bⁿ n^A (log n)^m (1 + o(1))`, with `σ` a sign and
//! `C > 0`, which is known as a rational number or only relative to the
//! same products. For a sum `s(n+1) = s(n) + f(n)` whose summand has such a
//! leading term, the Stolz-Cesàro theorem gives that of `s` when `Σ f`
//! diverges: `n^A log^m` has the sums `n^(A+1) log^m/(A+1)` for `A > -1`
//! and `log^(m+1)/(m+1)` for `A = -1`, and `bⁿ` with `b > 1` has
//! `bⁿ/(b-1)`. When it converges, `s` tends to a constant; its sign is known
//! only where all terms have one sign.
//!
//! K. Knopp, Theory and Application of Infinite Series, 2nd edition, 1951,
//! sections 5, 18, and 50.

use std::cmp::Ordering;

use verin_kernel::{Error, Integer, Rational};

use super::convergence::{Convergence, Test};
use super::growth::{Bound, leading};
use crate::difference_field::{Element, Tower};
use crate::field::{ConstantField, Field};

/// What is known of the constant of a leading term.
#[derive(Clone, Debug, PartialEq)]
enum Constant {
    /// This number times the constant of the named products.
    Relative { products: Vec<i32>, value: Rational },
    /// Only the sign.
    Signed(i32),
}

impl Constant {
    fn sign(&self) -> i32 {
        match self {
            Constant::Relative { value, .. } => value.signum(),
            Constant::Signed(sign) => *sign,
        }
    }
}

/// `C · growth · (1 + o(1))`, and no factor `(-1)ⁿ`.
#[derive(Clone, Debug, PartialEq)]
struct Leading {
    growth: Bound,
    constant: Constant,
}

/// The convergence of a sum of an element of a tower, by comparison with
/// the leading terms. With numbers as scales and exponents, the cases that
/// stay undecided are those where leading terms cancel or an unknown limit
/// of a convergent sum decides.
pub fn decide<K: ConstantField>(
    tower: &Tower<'_, K>,
    e: &Element<K::Element>,
) -> Result<Convergence<K::Element>, Error> {
    let bounded = super::convergence::of_element(tower, e)?;
    if bounded != Convergence::Undecided {
        return Ok(bounded);
    }
    let (plain, signed) = by_sign(tower, e)?;
    let plain = same_sign(tower, &plain)?;
    let signed = alternating(tower, &signed)?;
    Ok(match (plain, signed) {
        // A sum of a convergent and a divergent series diverges.
        (Some(true), Some(true)) => {
            // Not absolutely, or the bound would have shown it, unless the
            // bound was not sharp: only convergence is claimed.
            Convergence::Conditional(Test::Dirichlet)
        }
        (Some(true), Some(false)) => Convergence::Divergent(Test::Terms),
        (Some(false), Some(true)) => Convergence::Divergent(Test::Comparison),
        // Partial sums over pairs: see `both`.
        _ => both(tower, e)?,
    })
}

/// `e = plain + (-1)ⁿ signed`.
#[allow(clippy::type_complexity)]
fn by_sign<K: ConstantField>(
    tower: &Tower<'_, K>,
    e: &Element<K::Element>,
) -> Result<(Element<K::Element>, Element<K::Element>), Error> {
    let f = tower.functions;
    let (mut plain, mut signed) = (Element::zero(), Element::zero());
    for part in e.single_terms() {
        let has_sign = part.terms().next().is_some_and(|(key, _)| key.sign);
        if has_sign {
            signed = signed.add(f, &part.multiply(f, &tower.sign())?)?;
        } else {
            plain = plain.add(f, &part)?;
        }
    }
    Ok((plain, signed))
}

/// Whether the sum of an element without a sign converges.
fn same_sign<K: ConstantField>(
    tower: &Tower<'_, K>,
    e: &Element<K::Element>,
) -> Result<Option<bool>, Error> {
    if e.is_zero() {
        return Ok(Some(true));
    }
    if super::growth::bound(tower, e)?.is_some_and(|bound| bound.is_summable()) {
        return Ok(Some(true));
    }
    // All terms have one sign from some index on, and the size of terms
    // whose sum diverges.
    Ok(leading_term(tower, e)?
        .filter(|found| found.constant.sign() != 0 && !found.growth.is_summable())
        .map(|_| false))
}

/// Whether `Σ (-1)ⁿ e(n)` converges. It does when `e` tends to zero and
/// `Σ abs(e(n+1) - e(n))` converges (Dedekind's test), and it does not when
/// `e` does not tend to zero.
fn alternating<K: ConstantField>(
    tower: &Tower<'_, K>,
    e: &Element<K::Element>,
) -> Result<Option<bool>, Error> {
    if e.is_zero() {
        return Ok(Some(true));
    }
    if super::growth::bound(tower, e)?.is_some_and(|bound| bound.vanishes()) {
        let change = tower.shift(e)?.subtract(tower.functions, e)?;
        let varies = super::growth::bound(tower, &change)?;
        return Ok(varies.filter(Bound::is_summable).map(|_| true));
    }
    Ok(leading_term(tower, e)?
        .filter(|found| found.constant.sign() != 0 && !found.growth.vanishes())
        .map(|_| false))
}

/// Terms that do not tend to zero: one part is larger than the other.
fn both<K: ConstantField>(
    tower: &Tower<'_, K>,
    e: &Element<K::Element>,
) -> Result<Convergence<K::Element>, Error> {
    let (plain, signed) = by_sign(tower, e)?;
    let (Some(a), Some(b)) = (leading_term(tower, &plain)?, leading_term(tower, &signed)?) else {
        return Ok(Convergence::Undecided);
    };
    let larger = match a.growth.compare(&b.growth) {
        Ordering::Greater => &a,
        Ordering::Less => &b,
        Ordering::Equal => return Ok(Convergence::Undecided),
    };
    Ok(
        if larger.constant.sign() != 0 && !larger.growth.vanishes() {
            Convergence::Divergent(Test::Terms)
        } else {
            Convergence::Undecided
        },
    )
}

/// The leading term, for an element without `(-1)ⁿ`.
fn leading_term<K: ConstantField>(
    tower: &Tower<'_, K>,
    e: &Element<K::Element>,
) -> Result<Option<Leading>, Error> {
    let k = tower.functions.constants;
    let mut products = Vec::with_capacity(tower.products().len());
    for index in 0..tower.products().len() {
        let Some(growth) = super::growth::product_growth(tower, index)? else {
            return Ok(None);
        };
        products.push(growth);
    }
    let mut sums: Vec<Option<Leading>> = Vec::with_capacity(tower.sums().len());
    for difference in tower.sums() {
        k.check()?;
        let found = leading_with(tower, difference, &products, &sums)?;
        sums.push(match found {
            Some(found) => summed(tower, difference, found)?,
            None => None,
        });
    }
    leading_with(tower, e, &products, &sums)
}

/// The leading term of `s(n) = Σ f(j)`.
fn summed<K: ConstantField>(
    tower: &Tower<'_, K>,
    summand: &Element<K::Element>,
    found: Leading,
) -> Result<Option<Leading>, Error> {
    let k = tower.functions.constants;
    let run = k.ctx().run();
    let Leading { growth, constant } = found;
    if growth.is_summable() {
        let sign = constant_sign(tower, summand)?;
        return Ok(sign.map(|sign| Leading {
            growth: Bound::constant(),
            constant: Constant::Signed(sign),
        }));
    }
    let mut sum = growth.clone();
    let scale = if growth.factorial > 0 {
        // Σ_{j<n} f(j) ~ f(n-1), and f(n)/f(n-1) ~ b nᵈ.
        sum.power = growth.power.subtract(
            &Rational::from_integer(Integer::from_i64(growth.factorial)),
            run,
        )?;
        reciprocal(k, &growth.base)?
    } else if growth.base != Rational::ONE {
        reciprocal(k, &growth.base.subtract(&Rational::ONE, run)?)?
    } else {
        sum.power = growth.power.add(&Rational::ONE, run)?;
        if sum.power.is_zero() {
            sum.logarithm = growth.logarithm.saturating_add(1);
            let times = Integer::from_i64(i64::from(sum.logarithm));
            reciprocal(k, &Rational::from_integer(times))?
        } else {
            reciprocal(k, &sum.power)?
        }
    };
    let constant = match constant {
        Constant::Relative { products, value } => Constant::Relative {
            products,
            value: value.multiply(&scale, run)?,
        },
        signed => signed,
    };
    Ok(Some(Leading {
        growth: sum,
        constant,
    }))
}

fn reciprocal<K: Field>(k: &K, value: &Rational) -> Result<Rational, Error> {
    if value.is_zero() {
        return Err(crate::internal("a reciprocal of zero"));
    }
    Ok(Rational::ONE.divide(value, k.ctx().run())?)
}

/// The most terms whose sign is taken one by one.
const SIGNS: i64 = 1 << 10;

/// The sign of all values of a rational summand, when it is the same.
fn constant_sign<K: ConstantField>(
    tower: &Tower<'_, K>,
    e: &Element<K::Element>,
) -> Result<Option<i32>, Error> {
    let f = tower.functions;
    let k = f.constants;
    let Some(value) = e.as_rational(f) else {
        return Ok(None);
    };
    let Some(bound) = crate::product::root_bound(f, &value)? else {
        return Ok(None);
    };
    let last = Rational::from_integer(Integer::from_i64(tower.from.saturating_add(SIGNS)));
    if bound > last {
        return Ok(None);
    }
    // Past the bound the sign is that of the leading coefficient.
    let Some(lead) = k.rational_value(&value.numerator.leading_coefficient(k)) else {
        return Ok(None);
    };
    let sign = lead.signum();
    let mut at = tower.from;
    while Rational::from_integer(Integer::from_i64(at)) <= bound {
        k.check()?;
        let Some(own) = k.rational_value(&crate::sequence::value_at(f, &value, at)?) else {
            return Ok(None);
        };
        if own.signum() == -sign {
            return Ok(None);
        }
        at += 1;
    }
    Ok(Some(sign))
}

fn leading_with<K: ConstantField>(
    tower: &Tower<'_, K>,
    e: &Element<K::Element>,
    products: &[Bound],
    sums: &[Option<Leading>],
) -> Result<Option<Leading>, Error> {
    let f = tower.functions;
    let k = f.constants;
    let run = k.ctx().run();
    // The largest terms so far; `None` where a constant is unknown.
    let mut largest: Option<(Bound, Vec<Option<Constant>>)> = None;
    for (key, coefficient) in e.terms() {
        k.check()?;
        if key.sign {
            return Ok(None);
        }
        let own = leading(f, coefficient)?;
        let Some(mut value) = k.rational_value(&own.scale) else {
            return Ok(None);
        };
        let mut growth = Bound::constant();
        growth.power = Rational::from_integer(Integer::from_i64(own.degree));
        for (factor, exponent) in products.iter().zip(&key.products) {
            growth = growth.multiply(k, factor, i64::from(*exponent))?;
        }
        let mut exponents = key.products.clone();
        // `Some(sign)` once only the sign is known.
        let mut signed: Option<i32> = None;
        let mut known = true;
        for (index, exponent) in key.sums.iter().enumerate() {
            if *exponent == 0 {
                continue;
            }
            let Some(sum) = sums.get(index).and_then(Option::as_ref) else {
                // A convergent sum, or one that is not understood.
                match super::growth::sum_is_bounded(tower, index)? {
                    Some(true) => {
                        known = false;
                        continue;
                    }
                    _ => return Ok(None),
                }
            };
            growth = growth.multiply(k, &sum.growth, i64::from(*exponent))?;
            match &sum.constant {
                Constant::Relative {
                    products,
                    value: own,
                } => {
                    for _ in 0..*exponent {
                        value = value.multiply(own, run)?;
                        if exponents.len() < products.len() {
                            exponents.resize(products.len(), 0);
                        }
                        for (slot, exponent) in exponents.iter_mut().zip(products) {
                            *slot = slot.saturating_add(*exponent);
                        }
                    }
                }
                Constant::Signed(sign) => {
                    let own = if exponent % 2 == 0 { sign.abs() } else { *sign };
                    signed = Some(signed.unwrap_or(1) * own);
                }
            }
        }
        while exponents.last() == Some(&0) {
            exponents.pop();
        }
        // The constant of a product is its sign for large n times a
        // positive number, both unknown here.
        let constant = match (known, signed) {
            (false, _) => None,
            (true, None) => Some(Constant::Relative {
                products: exponents,
                value,
            }),
            (true, Some(sign)) if exponents.is_empty() => {
                Some(Constant::Signed(sign * value.signum()))
            }
            (true, Some(_)) => None,
        };
        largest = Some(match largest {
            Some((old, mut constants)) => match old.compare(&growth) {
                Ordering::Greater => (old, constants),
                Ordering::Equal => {
                    constants.push(constant);
                    (old, constants)
                }
                Ordering::Less => (growth, vec![constant]),
            },
            None => (growth, vec![constant]),
        });
    }
    let Some((growth, constants)) = largest else {
        return Ok(None);
    };
    let mut total: Option<Constant> = None;
    for constant in constants {
        let Some(constant) = constant else {
            return Ok(None);
        };
        total = Some(match (total, constant) {
            (None, constant) => constant,
            (
                Some(Constant::Relative { products, value }),
                Constant::Relative {
                    products: others,
                    value: other,
                },
            ) if products == others => Constant::Relative {
                products,
                value: value.add(&other, run)?,
            },
            (Some(a), b) if !has_products(&a) && !has_products(&b) && a.sign() == b.sign() => {
                Constant::Signed(a.sign())
            }
            _ => return Ok(None),
        });
    }
    Ok(total
        .filter(|constant| constant.sign() != 0)
        .map(|constant| Leading { growth, constant }))
}

/// Whether the sign also depends on that of a product.
fn has_products(constant: &Constant) -> bool {
    matches!(constant, Constant::Relative { products, .. } if !products.is_empty())
}
