//! Limits of quotients of polynomials in several real variables.
//!
//! Three answers come with a certificate: a finite limit, by a bound
//! ([`squeeze`]); an infinite one, by the same bound of the denominator; and
//! that there is none, by two paths ([`paths`]). The bound is found for
//! denominators with pure even powers that dominate their mixed terms; a
//! quotient can have a limit that is not proved this way, and the answer is
//! then incomplete. Deciding all cases needs quantifier elimination
//! (C. Cadavid, S. Molina, and J. D. Vélez, *Limits of quotients of
//! bivariate real analytic functions*, 2013, for two variables).
//!
//! Nothing here is public yet; docs/design/asymptotics.md proposes an
//! interface.

pub mod paths;
pub(crate) mod polynomial;
pub mod squeeze;

use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, Expr, FactBits, NodeView, Rational, StandardDomain, Value,
};

pub use paths::{Path, PathLimit};
pub use polynomial::{Fraction, Polynomial};
use polynomial::{Refusal, read};
pub use squeeze::Squeeze;

use crate::limit::outcome::{attempt, is_fatal};

/// Variables of one limit.
pub const LARGEST_COUNT: usize = 6;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Proof {
    /// The function is continuous at the point.
    Continuity,
    /// The bound of [`squeeze`], for the quotient in lowest terms. The
    /// limit's `order` is absent when it is infinite.
    Squeeze(Squeeze),
}

#[derive(Clone, Debug)]
pub enum Answer {
    Limit {
        /// A rational number, `∞`, or `-∞`.
        value: Expr,
        proof: Proof,
    },
    NoLimit {
        paths: Box<[Path; 2]>,
    },
    Incomplete {
        reason: String,
    },
}

/// The limit of `e` as the variables together approach the given values
/// along the reals, through points where `e` is defined. A limit at a pole
/// is claimed for real variables only, and nonexistence only for variables
/// that take all real values.
pub fn multivariable_limit(
    ctx: &Ctx<'_>,
    e: Expr,
    point: &[(Expr, Rational)],
) -> Result<Answer, Error> {
    if point.is_empty() || point.len() > LARGEST_COUNT {
        return Err(crate::invalid(
            "to",
            format!("a limit in several variables takes from 1 to {LARGEST_COUNT} of them"),
        ));
    }
    for (index, (variable, _)) in point.iter().enumerate() {
        if !matches!(ctx.view(*variable)?, NodeView::Symbol(_)) {
            return Err(crate::invalid(
                "to",
                "each variable of a limit must be a symbol, such as Symbol(\"x\")",
            ));
        }
        if point[..index].iter().any(|(other, _)| other == variable) {
            return Err(crate::invalid("to", "a variable is given twice"));
        }
    }
    match decide(ctx, e, point) {
        Ok(answer) => Ok(answer),
        Err(Refusal::Unsupported(reason)) => Ok(Answer::Incomplete {
            reason: reason.into(),
        }),
        Err(Refusal::Error(error)) if is_fatal(&error) => Err(error),
        Err(Refusal::Error(error)) => Ok(Answer::Incomplete {
            reason: error.message,
        }),
    }
}

/// `e` in lowest terms: a limit over its domain is one over the domain of
/// `e`, which is smaller, as long as the point is a limit point of it.
fn reduced(
    ctx: &Ctx<'_>,
    e: Expr,
    point: &[(Expr, Rational)],
    fraction: &Fraction,
) -> Result<Fraction, Refusal> {
    let canceled = match attempt(ctx.call_named("cancel", &[Value::Expr(e)])) {
        Ok(Some(Value::Expr(value))) => ctx.force(value)?,
        Ok(_) => return Ok(fraction.clone()),
        Err(crate::limit::outcome::Stop::Error(error)) => return Err(error.into()),
        Err(_) => return Ok(fraction.clone()),
    };
    let lowest = match read(ctx, canceled, point, 0) {
        Ok(lowest) => lowest,
        Err(Refusal::Unsupported(_)) => return Ok(fraction.clone()),
        Err(error) => return Err(error),
    };
    // Equal as fractions, whatever `cancel` did.
    let left = lowest.numerator.multiply(&fraction.denominator, ctx)?;
    let right = fraction.numerator.multiply(&lowest.denominator, ctx)?;
    Ok(if left == right && !lowest.denominator.is_zero() {
        lowest
    } else {
        fraction.clone()
    })
}

/// What the variables may be.
struct Ranges {
    /// All are real: the bound of [`squeeze`] uses that squares are not
    /// negative (`1/(x² + y²)` has poles near 0 for complex `x`, `y`).
    real: bool,
    /// Each takes all real values, so that a path may go anywhere:
    /// `x·y/(x + y) → 0` for positive `x` and `y`, but not for real ones.
    all_reals: bool,
}

/// Whether the variables have values arbitrarily near the point, by their
/// signs: a limit at -1 in a positive variable would say nothing, and so
/// would one in an integer.
fn is_approachable(ctx: &Ctx<'_>, point: &[(Expr, Rational)]) -> Result<bool, Error> {
    for (variable, value) in point {
        let facts = ctx.facts(*variable)?;
        if facts.domain.standard.contains(StandardDomain::INTEGERS) {
            return Ok(false);
        }
        let has = |bits| facts.bits.contains(bits);
        let positive = has(FactBits::POSITIVE) || has(FactBits::NONNEGATIVE);
        let negative = has(FactBits::NEGATIVE) || has(FactBits::NONPOSITIVE);
        if (positive && value.signum() < 0) || (negative && value.signum() > 0) {
            return Ok(false);
        }
    }
    Ok(true)
}

fn ranges(ctx: &Ctx<'_>, point: &[(Expr, Rational)]) -> Result<Ranges, Error> {
    let mut ranges = Ranges {
        real: true,
        all_reals: true,
    };
    for &(variable, _) in point {
        let NodeView::Symbol(id) = ctx.view(variable)? else {
            return Ok(Ranges {
                real: false,
                all_reals: false,
            });
        };
        ranges.real &= crate::limit::outcome::is_real(ctx, variable)?;
        // No declared domain means the complex numbers.
        let whole = match ctx.symbol_definition(id)?.domain {
            None => true,
            Some(domain) => match ctx.view(domain)? {
                NodeView::Call {
                    function,
                    arguments: [],
                } => ["Reals", "Complexes"]
                    .iter()
                    .any(|set| ctx.registry().function(set) == Some(function)),
                _ => false,
            },
        };
        let signs = FactBits::POSITIVE
            | FactBits::NEGATIVE
            | FactBits::ZERO
            | FactBits::NONZERO
            | FactBits::NONNEGATIVE
            | FactBits::NONPOSITIVE;
        ranges.all_reals &= whole && !ctx.facts(variable)?.bits.contains(signs);
    }
    Ok(ranges)
}

/// The denominators canceled at construction, which the guards of `e` name:
/// a path must avoid their zeros.
fn guarded_domain(
    ctx: &Ctx<'_>,
    e: Expr,
    point: &[(Expr, Rational)],
    mut fraction: Fraction,
) -> Result<Option<Fraction>, Refusal> {
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        ctx.check()?;
        match ctx.view(e)? {
            NodeView::Guarded { value, conditions } => {
                for &condition in conditions {
                    let Some(u) = crate::series::requirements::nonzero_argument(ctx, condition)?
                    else {
                        return Ok(None);
                    };
                    let u = read(ctx, u, point, 0)?;
                    if u.numerator.is_zero() {
                        return Ok(None);
                    }
                    for factor in [&u.numerator, &u.denominator] {
                        fraction.numerator = fraction.numerator.multiply(factor, ctx)?;
                        fraction.denominator = fraction.denominator.multiply(factor, ctx)?;
                    }
                }
                stack.push(value);
            }
            NodeView::Call { arguments, .. } => stack.extend_from_slice(arguments),
            _ => {}
        }
    }
    Ok(Some(fraction))
}

fn decide(ctx: &Ctx<'_>, e: Expr, point: &[(Expr, Rational)]) -> Result<Answer, Refusal> {
    if !is_approachable(ctx, point)? {
        return Err(Refusal::Unsupported(
            "the declared domain of a variable has no values near its point",
        ));
    }
    let as_given = read(ctx, e, point, 0)?;
    if as_given.denominator.is_zero() {
        return Err(Refusal::Unsupported("the expression divides by zero"));
    }
    let Some(as_given) = guarded_domain(ctx, e, point, as_given)? else {
        return Err(Refusal::Unsupported(
            "a condition of the input that is not of the form u ≠ 0",
        ));
    };
    let fraction = reduced(ctx, e, point, &as_given)?;
    let run = ctx.run();
    let bottom = fraction.denominator.at_zero();
    let top = fraction.numerator.at_zero();
    if !bottom.is_zero() {
        let value = top.divide(&bottom, run).map_err(Error::from)?;
        return Ok(Answer::Limit {
            value: ctx.rational(value)?,
            proof: Proof::Continuity,
        });
    }
    let ranges = ranges(ctx, point)?;
    let found = squeeze::find(ctx, &fraction.denominator)?;
    if ranges.real
        && let Some((powers, scales)) = &found
        && let Some((margin, sign)) = squeeze::margin(ctx, &fraction.denominator, powers, scales)?
    {
        if !top.is_zero() {
            // P → P(0) ≠ 0 and σ·Q → 0⁺.
            let infinity = if top.signum() * sign > 0 {
                F::Infinity
            } else {
                F::NegativeInfinity
            };
            return Ok(Answer::Limit {
                value: ctx.construct_builtin(infinity, &[])?,
                proof: Proof::Squeeze(Squeeze {
                    powers: powers.clone(),
                    scales: scales.clone(),
                    margin,
                    order: None,
                }),
            });
        }
        let value = candidate(ctx, &fraction, powers)?;
        if let Some(order) = squeeze::order(ctx, &fraction, &value, powers)? {
            return Ok(Answer::Limit {
                value: ctx.rational(value)?,
                proof: Proof::Squeeze(Squeeze {
                    powers: powers.clone(),
                    scales: scales.clone(),
                    margin,
                    order,
                }),
            });
        }
    }
    if !ranges.all_reals {
        return Err(Refusal::Unsupported(
            "two paths are only searched for variables that take all real values",
        ));
    }
    let weights = found.and_then(|(powers, _)| {
        let common = powers
            .iter()
            .try_fold(1u32, |a, b| common_multiple(a, *b))?;
        Some(powers.iter().map(|k| common / k).collect())
    });
    if let Some(paths) = paths::find(ctx, &as_given, weights)? {
        return Ok(Answer::NoLimit {
            paths: Box::new(paths),
        });
    }
    Ok(Answer::Incomplete {
        reason: "neither a bound of the denominator nor two paths with different limits were found"
            .into(),
    })
}

fn common_multiple(a: u32, b: u32) -> Option<u32> {
    let (mut x, mut y) = (a, b);
    while y > 0 {
        (x, y) = (y, x % y);
    }
    (a / x).checked_mul(b).filter(|value| *value <= 1_000)
}

/// The only value the limit can have: that along the first variable.
fn candidate(ctx: &Ctx<'_>, fraction: &Fraction, powers: &[u32]) -> Result<Rational, Refusal> {
    let mut exponents = vec![0; powers.len()];
    exponents[0] = powers[0];
    let (Some(top), Some(bottom)) = (
        fraction.numerator.terms.get(&exponents),
        fraction.denominator.terms.get(&exponents),
    ) else {
        return Ok(Rational::ZERO);
    };
    Ok(top.divide(bottom, ctx.run()).map_err(Error::from)?)
}

/// Checks an answer from the expression alone: the certificate's inequality
/// or the two paths, without the search that found them.
pub fn verify(
    ctx: &Ctx<'_>,
    e: Expr,
    point: &[(Expr, Rational)],
    answer: &Answer,
) -> Result<bool, Error> {
    // It claims nothing, also where the expression can't be read.
    if matches!(answer, Answer::Incomplete { .. }) {
        return Ok(true);
    }
    match verify_answer(ctx, e, point, answer) {
        Ok(holds) => Ok(holds),
        Err(Refusal::Unsupported(_)) => Ok(false),
        Err(Refusal::Error(error)) => Err(error),
    }
}

fn verify_answer(
    ctx: &Ctx<'_>,
    e: Expr,
    point: &[(Expr, Rational)],
    answer: &Answer,
) -> Result<bool, Refusal> {
    if !is_approachable(ctx, point)? {
        return Ok(false);
    }
    let Some(as_given) = guarded_domain(ctx, e, point, read(ctx, e, point, 0)?)? else {
        return Ok(false);
    };
    match answer {
        Answer::Incomplete { .. } => Ok(true),
        Answer::NoLimit { paths } => {
            let [a, b] = paths.as_ref();
            Ok(ranges(ctx, point)?.all_reals
                && a.limit != b.limit
                && a.coordinates.len() == point.len()
                && b.coordinates.len() == point.len()
                && paths::limit_along(ctx, &as_given, &a.coordinates)?.as_ref() == Some(&a.limit)
                && paths::limit_along(ctx, &as_given, &b.coordinates)?.as_ref() == Some(&b.limit))
        }
        Answer::Limit { value, proof } => {
            if as_given.denominator.is_zero() {
                return Ok(false);
            }
            let fraction = reduced(ctx, e, point, &as_given)?;
            let finite = match ctx.view(*value)? {
                NodeView::Integer(n) => Some(Rational::from_integer(n.clone())),
                NodeView::Rational(q) => Some(q.clone()),
                _ => None,
            };
            match (proof, finite) {
                (Proof::Continuity, Some(value)) => {
                    let bottom = fraction.denominator.at_zero();
                    Ok(!bottom.is_zero()
                        && bottom.multiply(&value, ctx.run())? == fraction.numerator.at_zero())
                }
                (Proof::Squeeze(_), _) if !ranges(ctx, point)?.real => Ok(false),
                (Proof::Squeeze(bound), Some(value)) => {
                    squeeze::check(ctx, &fraction, &value, bound)
                }
                (Proof::Squeeze(bound), None) => {
                    let found =
                        squeeze::margin(ctx, &fraction.denominator, &bound.powers, &bound.scales)?;
                    let Some((margin, sign)) = found else {
                        return Ok(false);
                    };
                    let up = ctx.construct_builtin(F::Infinity, &[])?;
                    let down = ctx.construct_builtin(F::NegativeInfinity, &[])?;
                    let sign = fraction.numerator.at_zero().signum() * sign;
                    Ok(margin == bound.margin
                        && bound.order.is_none()
                        && ((sign > 0 && *value == up) || (sign < 0 && *value == down)))
                }
                (Proof::Continuity, None) => Ok(false),
            }
        }
    }
}
