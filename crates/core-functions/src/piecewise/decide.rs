//! Deciding a condition from build-time facts alone: sufficient conditions
//! only, so `True` and `False` are proofs and anything else is `Unknown`.
//! No search: constants, connectives, relations between exact numbers or
//! identical sides, the sign facts of a relation's difference, and
//! membership of exact numbers and of values whose facts place them in a
//! standard set.

use std::cmp::Ordering;

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, FactBits, IdSet, NodeView, StandardDomain, Truth,
};

use crate::facts::{nonnegative, nonpositive, nonzero};

/// Decides `condition` from facts.
pub fn decide(ctx: &Ctx<'_>, condition: Expr) -> Result<Truth, Error> {
    ctx.check()?;
    use BuiltinFunction as F;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(condition)?
    else {
        return Ok(Truth::Unknown);
    };
    let is = |builtin: BuiltinFunction| function == builtin.id();
    if is(F::True) {
        return Ok(Truth::True);
    }
    if is(F::False) {
        return Ok(Truth::False);
    }
    if is(F::And) || is(F::Or) {
        let (stop, rest) = if is(F::And) {
            (Truth::False, Truth::True)
        } else {
            (Truth::True, Truth::False)
        };
        let mut result = rest;
        for &part in arguments {
            match decide(ctx, part)? {
                truth if truth == stop => return Ok(stop),
                Truth::Unknown | Truth::UnknownWith(_) => {
                    // A later absorbing constant cannot skip a pole in an
                    // earlier test that is evaluated first.
                    if !condition_is_total(ctx, part)? {
                        return Ok(Truth::Unknown);
                    }
                    result = Truth::Unknown;
                }
                _ => {}
            }
        }
        return Ok(result);
    }
    match *arguments {
        [part] if is(F::Not) => Ok(negate(decide(ctx, part)?)),
        [left, right] if is(F::Implies) => match decide(ctx, left)? {
            Truth::False => Ok(Truth::True),
            Truth::True => decide(ctx, right),
            _ if condition_is_total(ctx, left)? && decide(ctx, right)? == Truth::True => {
                Ok(Truth::True)
            }
            _ => Ok(Truth::Unknown),
        },
        [left, right] if is(F::Equal) => equal(ctx, left, right),
        [left, right] if is(F::NotEqual) => Ok(negate(equal(ctx, left, right)?)),
        [left, right] if is(F::Greater) => order(ctx, left, right, false),
        [left, right] if is(F::GreaterOrEqual) => order(ctx, left, right, true),
        [left, right] if is(F::Less) => order(ctx, right, left, false),
        [left, right] if is(F::LessOrEqual) => order(ctx, right, left, true),
        [element, set] if is(F::Element) => membership(ctx, element, set),
        _ => Ok(Truth::Unknown),
    }
}

/// Sufficient evidence that evaluating a predicate cannot hit a pole.
/// For a connective, requiring every part to be total is conservative:
/// short-circuit evaluation may need fewer of them at any one point.
pub(super) fn condition_is_total(ctx: &Ctx<'_>, condition: Expr) -> Result<bool, Error> {
    use BuiltinFunction as F;
    let mut pending = vec![condition];
    let mut seen = IdSet::default();
    while let Some(next) = pending.pop() {
        if !seen.insert(next) {
            continue;
        }
        ctx.check()?;
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(next)?
        else {
            return Ok(false);
        };
        if function == F::True.id() || function == F::False.id() {
            continue;
        }
        if [F::And, F::Or, F::Implies, F::Not]
            .iter()
            .any(|f| f.id() == function)
        {
            pending.extend_from_slice(arguments);
        } else if [
            F::Equal,
            F::NotEqual,
            F::Greater,
            F::GreaterOrEqual,
            F::Less,
            F::LessOrEqual,
        ]
        .iter()
        .any(|f| f.id() == function)
        {
            for &value in arguments {
                if !crate::guards::defined(ctx, value)? {
                    return Ok(false);
                }
            }
        } else {
            return Ok(false);
        }
    }
    Ok(true)
}

fn negate(truth: Truth) -> Truth {
    match truth {
        Truth::True => Truth::False,
        Truth::False => Truth::True,
        Truth::Unknown | Truth::UnknownWith(_) => Truth::Unknown,
    }
}

fn decided(holds: bool) -> Truth {
    if holds { Truth::True } else { Truth::False }
}

/// An exact rational number, if `e` is one.
fn exact(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(value) => Some(Rational::from_integer(value.clone())),
        NodeView::Rational(value) => Some(value.clone()),
        _ => None,
    })
}

/// The fact bits of `left - right`, built through construction; `None`
/// where the difference is undefined.
fn difference(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<Option<FactBits>, Error> {
    let minus_one = ctx.integer(Integer::from_i64(-1))?;
    let built = ctx
        .multiply(minus_one, right)
        .and_then(|negated| ctx.add(left, negated));
    match built {
        Ok(difference) => {
            if matches!(ctx.view(difference)?, NodeView::Guarded { .. }) {
                return Ok(None);
            }
            Ok(Some(ctx.facts(difference)?.bits))
        }
        Err(Error {
            kind: ErrorKind::Undefined { .. },
            ..
        }) => Ok(None),
        Err(error) => Err(error),
    }
}

fn equal(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<Truth, Error> {
    if left == right {
        return Ok(if crate::guards::defined(ctx, left)? {
            Truth::True
        } else {
            Truth::Unknown
        });
    }
    if let (Some(a), Some(b)) = (exact(ctx, left)?, exact(ctx, right)?) {
        return Ok(decided(a == b));
    }
    let truth = match difference(ctx, left, right)? {
        Some(bits) if bits.contains(FactBits::ZERO) => Truth::True,
        Some(bits) if nonzero(bits) => Truth::False,
        _ => Truth::Unknown,
    };
    require_total_operands(ctx, left, right, truth)
}

/// `left > right`, or `left ≥ right` when `or_equal`.
fn order(ctx: &Ctx<'_>, left: Expr, right: Expr, or_equal: bool) -> Result<Truth, Error> {
    if let (Some(a), Some(b)) = (exact(ctx, left)?, exact(ctx, right)?) {
        let ordering = a.cmp(&b);
        return Ok(decided(match or_equal {
            true => ordering != Ordering::Less,
            false => ordering == Ordering::Greater,
        }));
    }
    let Some(bits) = difference(ctx, left, right)? else {
        return Ok(Truth::Unknown);
    };
    let positive = bits.contains(FactBits::POSITIVE);
    let negative = bits.contains(FactBits::NEGATIVE);
    let truth = match or_equal {
        false if positive => Truth::True,
        false if nonpositive(bits) => Truth::False,
        true if nonnegative(bits) => Truth::True,
        true if negative => Truth::False,
        _ => Truth::Unknown,
    };
    require_total_operands(ctx, left, right, truth)
}

fn require_total_operands(
    ctx: &Ctx<'_>,
    left: Expr,
    right: Expr,
    truth: Truth,
) -> Result<Truth, Error> {
    if matches!(truth, Truth::True | Truth::False)
        && (!crate::guards::defined(ctx, left)? || !crate::guards::defined(ctx, right)?)
    {
        return Ok(Truth::Unknown);
    }
    Ok(truth)
}

/// Membership in a standard number set (with sign facts), as the sets
/// crate describes the set. Exact numbers are decided either way; other
/// values only when their facts prove membership.
fn membership(ctx: &Ctx<'_>, element: Expr, set: Expr) -> Result<Truth, Error> {
    let truth = membership_at(ctx, element, set, 64)?;
    if matches!(truth, Truth::True | Truth::False) && !crate::guards::defined(ctx, element)? {
        return Ok(Truth::Unknown);
    }
    Ok(truth)
}

fn membership_at(ctx: &Ctx<'_>, element: Expr, set: Expr, remaining: u8) -> Result<Truth, Error> {
    if ctx.facts(element)?.domain.custom == Some(set) {
        return Ok(Truth::True);
    }
    if let NodeView::Call {
        function,
        arguments: [lo, hi, left, right],
    } = ctx.view(set)?
        && Some(function) == ctx.registry().function("Interval")
        && let (Some(a), Some(x), Some(b)) =
            (exact(ctx, *lo)?, exact(ctx, element)?, exact(ctx, *hi)?)
    {
        let (l, r) = (decide(ctx, *left)?, decide(ctx, *right)?);
        if matches!(l, Truth::True | Truth::False) && matches!(r, Truth::True | Truth::False) {
            return Ok(decided(
                (a < x || (l == Truth::False && a == x))
                    && (x < b || (r == Truth::False && x == b)),
            ));
        }
    }
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(set)?
        && Some(function) == ctx.registry().function("FiniteSet")
    {
        let mut result = Truth::False;
        for &member in arguments {
            ctx.check()?;
            match equal(ctx, element, member)? {
                Truth::True => return Ok(Truth::True),
                Truth::Unknown | Truth::UnknownWith(_) => result = Truth::Unknown,
                Truth::False => {}
            }
        }
        return Ok(result);
    }
    // Member facts are necessary, not sufficient, for intervals and plug-in
    // sets. Only the standard sets are characterized by these bits.
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(set)?
    else {
        return Ok(Truth::Unknown);
    };
    let Some(descriptor) = ctx.registry().function_descriptor(function) else {
        return Ok(Truth::Unknown);
    };
    if !arguments.is_empty() {
        let next = |part| membership_at(ctx, element, part, remaining - 1);
        if remaining == 0 || !descriptor.decorations.is_empty() {
            return Ok(Truth::Unknown);
        }
        match (descriptor.name.as_str(), arguments) {
            ("union", parts) => {
                let mut result = Truth::False;
                for &part in parts {
                    ctx.check()?;
                    match next(part)? {
                        Truth::True => return Ok(Truth::True),
                        Truth::False => (),
                        _ => result = Truth::Unknown,
                    }
                }
                return Ok(result);
            }
            ("intersection" | "difference", &[a, b]) => {
                ctx.check()?;
                let left = next(a)?;
                if left == Truth::False {
                    return Ok(Truth::False);
                }
                let mut right = next(b)?;
                if descriptor.name == "difference" {
                    right = negate(right);
                }
                return Ok(match (left, right) {
                    (_, Truth::False) => Truth::False,
                    (Truth::True, Truth::True) => Truth::True,
                    _ => Truth::Unknown,
                });
            }
            _ => return Ok(Truth::Unknown),
        }
    }
    if !descriptor.decorations.is_empty()
        || !matches!(
            descriptor.name.as_str(),
            "Naturals"
                | "Integers"
                | "Rationals"
                | "Reals"
                | "Complexes"
                | "PositiveReals"
                | "NegativeReals"
                | "NonpositiveReals"
                | "NonnegativeReals"
        )
    {
        return Ok(Truth::Unknown);
    }
    let Some(set_facts) = ctx.domain_facts(set)? else {
        return Ok(Truth::Unknown);
    };
    if set_facts.domain.custom.is_some() || set_facts.domain.shape.is_some() {
        return Ok(Truth::Unknown);
    }
    let standard = set_facts.domain.standard;
    let signs = set_facts.bits.0
        & (FactBits::POSITIVE
            | FactBits::NEGATIVE
            | FactBits::ZERO
            | FactBits::NONZERO
            | FactBits::NONNEGATIVE
            | FactBits::NONPOSITIVE);
    if let Some(value) = exact(ctx, element)? {
        let Some(member) = number_in(&value, standard) else {
            return Ok(Truth::Unknown);
        };
        let sign = value.signum();
        let signs_hold = [
            (FactBits::POSITIVE, sign > 0),
            (FactBits::NEGATIVE, sign < 0),
            (FactBits::ZERO, sign == 0),
            (FactBits::NONZERO, sign != 0),
            (FactBits::NONNEGATIVE, sign >= 0),
            (FactBits::NONPOSITIVE, sign <= 0),
        ]
        .iter()
        .all(|&(flag, holds)| signs & flag == 0 || holds);
        return Ok(decided(member && signs_hold));
    }
    let facts = ctx.facts(element)?;
    let strongest = [
        StandardDomain::NATURALS,
        StandardDomain::INTEGERS,
        StandardDomain::RATIONALS,
        StandardDomain::REALS,
        StandardDomain::COMPLEXES,
    ]
    .into_iter()
    .find(|&flag| standard.contains(flag));
    let Some(strongest) = strongest else {
        return Ok(Truth::Unknown);
    };
    let in_set = facts.domain.shape.is_none() && facts.domain.standard.contains(strongest);
    Ok(if in_set && facts.bits.0 & signs == signs {
        Truth::True
    } else {
        Truth::Unknown
    })
}

/// Whether a rational number lies in the strongest standard set of
/// `standard`; `None` for a set this does not know.
fn number_in(value: &Rational, standard: StandardDomain) -> Option<bool> {
    if standard.contains(StandardDomain::NATURALS) {
        Some(value.is_integer() && value.signum() >= 0)
    } else if standard.contains(StandardDomain::INTEGERS) {
        Some(value.is_integer())
    } else if standard.contains(StandardDomain::RATIONALS)
        || standard.contains(StandardDomain::REALS)
        || standard.contains(StandardDomain::COMPLEXES)
    {
        Some(true)
    } else {
        None
    }
}
