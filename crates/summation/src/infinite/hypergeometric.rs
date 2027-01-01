//! Values of hypergeometric series `Σ (a₁)ₙ⋯(aₚ)ₙ/((b₁)ₙ⋯(b_q)ₙ) zⁿ/n!`.
//!
//! The quotient of consecutive terms gives the parameters, and a theorem is
//! used when the parameters satisfy its equations exactly. Its hypotheses
//! are decided for numbers and become conditions for parameters. A value is
//! a product of gamma functions; [`verify`] tests the equations and the
//! hypotheses again from the theorem's statement.

use verin_kernel::{Error, Integer, Rational};

pub use super::theorems::Theorem;
use super::theorems::{candidates, statement};
use crate::field::{ConstantField, Field, Fraction, FunctionField, roots};
use crate::polynomial::{self, Polynomial};
use crate::shift::shift;

/// The most parameters of each kind that are matched.
const PARAMETERS: usize = 5;

#[derive(Clone, Debug, PartialEq)]
pub struct Series<E> {
    pub upper: Vec<E>,
    /// Without the one that stands for `n!`.
    pub lower: Vec<E>,
    pub argument: E,
}

/// A hypothesis of a theorem.
#[derive(Clone, Debug, PartialEq)]
pub enum Condition<E> {
    PositiveRealPart(E),
    /// Not `0, -1, -2, …`.
    NotNonpositiveInteger(E),
    /// One of `0, 1, 2, …`.
    NonnegativeInteger(E),
    /// `(base)_count ≠ 0`.
    PochhammerNonzero {
        base: E,
        count: E,
    },
    /// The magnitude is less than one.
    InUnitDisk(E),
    /// `|z| < 1`, or `|z| = 1`, `z ≠ 1`, and the other number has a positive
    /// real part: where `Σ (a)ₙ zⁿ/n!` converges, with `1 - a` there, except
    /// for `z = 1` and for a series that ends.
    InBinomialDisk {
        argument: E,
        border: E,
    },
}

impl<E: Clone + PartialEq> Condition<E> {
    /// Whether the condition holds, when it is about numbers.
    pub fn decide<K: ConstantField<Element = E>>(&self, k: &K) -> Result<Option<bool>, Error> {
        let run = k.ctx().run();
        Ok(match self {
            Condition::PositiveRealPart(e) => k.rational_value(e).map(|v| v.signum() > 0),
            Condition::NotNonpositiveInteger(e) => k
                .rational_value(e)
                .map(|v| !(v.is_integer() && v.signum() <= 0)),
            Condition::NonnegativeInteger(e) => k
                .rational_value(e)
                .map(|v| v.is_integer() && v.signum() >= 0),
            Condition::PochhammerNonzero { base, count } => {
                match (k.rational_value(base), k.rational_value(count)) {
                    // A factor base + j with 0 ≤ j < count vanishes?
                    (Some(base), Some(count)) => Some(
                        !(base.is_integer()
                            && base.signum() <= 0
                            && base.negate().subtract(&count, run)?.signum() < 0),
                    ),
                    _ => None,
                }
            }
            Condition::InUnitDisk(e) => match k.rational_value(e) {
                Some(v) => Some(v.abs().subtract(&Rational::ONE, run)?.signum() < 0),
                None => None,
            },
            Condition::InBinomialDisk { argument, border } => match k.rational_value(argument) {
                Some(v) if v.abs() != Rational::ONE => {
                    Some(v.abs().subtract(&Rational::ONE, run)?.signum() < 0)
                }
                Some(v) if v == Rational::ONE => Some(false),
                Some(_) => k.rational_value(border).map(|v| v.signum() > 0),
                None => None,
            },
        })
    }
}

/// `scale · Π bⱼ^eⱼ · π^(h/2) · Π Γ(gⱼ)^±1 · Π (pⱼ)_cⱼ^±1 · exp(x)`.
#[derive(Clone, Debug, PartialEq)]
pub struct Value<E> {
    pub scale: E,
    /// Positive bases, or bases with positive real part, and exponents.
    pub powers: Vec<(E, E)>,
    /// The exponent of `√π`.
    pub root_of_pi: i64,
    /// Arguments of gamma functions, and whether they are in the numerator.
    /// A pole in a denominator makes the value zero.
    pub gammas: Vec<(E, bool)>,
    /// `(base)_count`, and whether it is in the numerator.
    pub pochhammers: Vec<(E, E, bool)>,
    pub exponential: Option<E>,
}

impl<E> Value<E> {
    pub(super) fn one<K: Field<Element = E>>(k: &K) -> Self {
        Value {
            scale: k.one(),
            powers: Vec::new(),
            root_of_pi: 0,
            gammas: Vec::new(),
            pochhammers: Vec::new(),
            exponential: None,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Closed<E> {
    pub theorem: Theorem,
    /// The parameters of the theorem, in the order of its statement.
    pub parameters: Vec<E>,
    pub value: Value<E>,
    /// The hypotheses that are not decided by the facts of the constants.
    pub conditions: Vec<Condition<E>>,
}

/// `Σ_{n≥from} t(n) / t(from)` as a series, from the quotient of
/// consecutive terms; `None` when it has roots outside the constants.
pub fn series_of<K: ConstantField>(
    f: &FunctionField<'_, K>,
    ratio: &Fraction<K::Element>,
    from: i64,
) -> Result<Option<Series<K::Element>>, Error> {
    let k = f.constants;
    if f.is_zero(ratio) {
        return Ok(None);
    }
    let parameters = |p: &Polynomial<K::Element>| -> Result<Option<Vec<K::Element>>, Error> {
        let p = shift(k, p, from)?;
        if roots(k, &p)?.1 {
            return Ok(None);
        }
        let mut found = Vec::new();
        for (factor, multiplicity) in k.factor(&p)? {
            for _ in 0..multiplicity {
                found.push(factor.coefficient(k, 0));
            }
        }
        Ok(Some(found))
    };
    let (Some(mut upper), Some(mut lower)) = (
        parameters(&ratio.numerator)?,
        parameters(&ratio.denominator)?,
    ) else {
        return Ok(None);
    };
    // The factor n + 1 of n!, or one more above and below.
    match lower.iter().position(|b| k.is_one(b)) {
        Some(index) => {
            lower.swap_remove(index);
        }
        None => upper.push(k.one()),
    }
    Ok(Some(Series {
        upper,
        lower,
        argument: ratio.numerator.leading_coefficient(k),
    }))
}

/// The quotient of consecutive terms of a series.
pub fn ratio_of<K: ConstantField>(
    f: &FunctionField<'_, K>,
    series: &Series<K::Element>,
) -> Result<Fraction<K::Element>, Error> {
    let k = f.constants;
    let mut above = Polynomial::constant(k, series.argument.clone());
    for a in &series.upper {
        let factor = Polynomial::new(k, vec![a.clone(), k.one()]);
        above = polynomial::multiply(k, &above, &factor)?;
    }
    let mut below = Polynomial::new(k, vec![k.one(), k.one()]);
    for b in &series.lower {
        let factor = Polynomial::new(k, vec![b.clone(), k.one()]);
        below = polynomial::multiply(k, &below, &factor)?;
    }
    f.fraction(&above, &below)
}

/// The value by the first theorem that applies, with those for series that
/// end last. A hypothesis that fails for numbers rules a theorem out; one
/// that is not decided is returned.
pub fn closed_form<K: ConstantField>(
    k: &K,
    series: &Series<K::Element>,
) -> Result<Option<Closed<K::Element>>, Error> {
    if series.upper.len() > PARAMETERS || series.lower.len() > PARAMETERS {
        return Ok(None);
    }
    let mut found = candidates(k, series)?;
    found.sort_by_key(|(theorem, _)| *theorem == Theorem::Saalschuetz);
    for (theorem, parameters) in found {
        k.check()?;
        let stated = statement(k, theorem, &parameters)?;
        if let Some(conditions) = undecided(k, &stated.hypotheses)? {
            let closed = Closed {
                theorem,
                parameters,
                value: stated.value,
                conditions,
            };
            if !verify(k, series, &closed)? {
                return Err(crate::internal("a summation theorem fails its check"));
            }
            return Ok(Some(closed));
        }
    }
    Ok(None)
}

/// The conditions that are not decided, or `None` when one fails, or holds
/// for finitely many values of a symbol only.
fn undecided<K: ConstantField>(
    k: &K,
    conditions: &[Condition<K::Element>],
) -> Result<Option<Vec<Condition<K::Element>>>, Error> {
    let mut open = Vec::new();
    for condition in conditions {
        if let Condition::PochhammerNonzero { base, count } = condition
            && k.rational_value(count).is_none()
            && k.integer_value(base).is_some_and(|base| base <= 0)
        {
            return Ok(None);
        }
        match condition.decide(k)? {
            Some(true) => {}
            Some(false) => return Ok(None),
            None => open.push(condition.clone()),
        }
    }
    Ok(Some(open))
}

/// Whether the closed form is the theorem's statement for this series: the
/// series of the statement has the same parameters in some order, the value
/// is the same, and no hypothesis is left out.
pub fn verify<K: ConstantField>(
    k: &K,
    series: &Series<K::Element>,
    closed: &Closed<K::Element>,
) -> Result<bool, Error> {
    let stated = statement(k, closed.theorem, &closed.parameters)?;
    let Some(open) = undecided(k, &stated.hypotheses)? else {
        return Ok(false);
    };
    Ok(stated.series.argument == series.argument
        && same_elements(&stated.series.upper, &series.upper)
        && same_elements(&stated.series.lower, &series.lower)
        && stated.value == closed.value
        && open
            .iter()
            .all(|condition| closed.conditions.contains(condition)))
}

fn same_elements<E: PartialEq>(a: &[E], b: &[E]) -> bool {
    let mut used = vec![false; b.len()];
    a.len() == b.len()
        && a.iter().all(
            |x| match (0..b.len()).find(|&index| !used[index] && b[index] == *x) {
                Some(index) => {
                    used[index] = true;
                    true
                }
                None => false,
            },
        )
}

/// The exact value of a series that ends, with a numeric upper parameter
/// `-N`, and no lower parameter that vanishes before; `None` otherwise.
pub fn terminating_sum<K: ConstantField>(
    k: &K,
    series: &Series<K::Element>,
    terms: i64,
) -> Result<Option<K::Element>, Error> {
    let Some(last) = series
        .upper
        .iter()
        .filter_map(|a| k.integer_value(a))
        .filter(|a| *a <= 0)
        .max()
    else {
        return Ok(None);
    };
    if last < -terms {
        return Ok(None);
    }
    let mut term = k.one();
    let mut sum = k.one();
    for n in 0..-last {
        k.check()?;
        term = k.multiply(&term, &series.argument)?;
        for a in &series.upper {
            term = k.multiply(&term, &k.add(a, &k.integer(n)?)?)?;
        }
        let mut below = k.integer(n + 1)?;
        for b in &series.lower {
            below = k.multiply(&below, &k.add(b, &k.integer(n)?)?)?;
        }
        if k.is_zero(&below) {
            return Ok(None);
        }
        term = k.divide(&term, &below)?;
        sum = k.add(&sum, &term)?;
    }
    Ok(Some(sum))
}

/// `value` as a rational number.
pub(super) fn is_ratio<K: ConstantField>(
    k: &K,
    value: &K::Element,
    numerator: i64,
    denominator: i64,
) -> Result<bool, Error> {
    let expected = Rational::new(
        Integer::from_i64(numerator),
        Integer::from_i64(denominator),
        k.ctx().run(),
    )?;
    Ok(k.rational_value(value) == Some(expected))
}
