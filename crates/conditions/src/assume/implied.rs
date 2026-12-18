//! What a condition says about the expressions it mentions, as facts.
//!
//! Only sufficient conditions are used: a fact is claimed for an expression
//! only when every value satisfying the condition has it. Conditions this
//! does not understand imply nothing (they stay attached as guards).

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, FactBits, NodeView};

use super::facts::Known;

/// One fact a condition implies about one expression.
pub(crate) struct Implication {
    pub key: Expr,
    pub known: Known,
    /// The condition holds exactly when `key` has these facts, so facts
    /// already known for `key` prove it (as `t >= 0` for a nonnegative `t`).
    pub exact: bool,
}

/// The implications of one condition (not a conjunction: those are split
/// first). `known` gives the facts in effect for the other side of a
/// relation, so chains such as `x > y`, `y > 0` are followed.
pub(crate) fn implications(
    ctx: &Ctx<'_>,
    condition: Expr,
    known: &dyn Fn(Expr) -> Result<Known, Error>,
) -> Result<Vec<Implication>, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(condition)?
    else {
        return Ok(Vec::new());
    };
    let &[left, right] = arguments else {
        return Ok(Vec::new());
    };
    let relation = |strict, low, high| order(low, high, strict, known);
    Ok(match function {
        f if f == BuiltinFunction::NotEqual.id() => not_equal(left, right, known)?,
        f if f == BuiltinFunction::Equal.id() => equal(left, right, known)?,
        f if f == BuiltinFunction::Less.id() => relation(true, left, right)?,
        f if f == BuiltinFunction::LessOrEqual.id() => relation(false, left, right)?,
        f if f == BuiltinFunction::Greater.id() => relation(true, right, left)?,
        f if f == BuiltinFunction::GreaterOrEqual.id() => relation(false, right, left)?,
        f if f == BuiltinFunction::Element.id() => match ctx.domain_facts(right) {
            Err(Error {
                kind: verin_kernel::ErrorKind::InvalidArgument { .. },
                ..
            }) => Vec::new(),
            Err(error) => return Err(error),
            Ok(Some(facts)) => vec![Implication {
                key: left,
                known: Known::of(&facts),
                exact: false,
            }],
            Ok(None) => Vec::new(),
        },
        _ => Vec::new(),
    })
}

/// `a ≠ 0` says exactly that `a` is nonzero.
fn not_equal(
    left: Expr,
    right: Expr,
    known: &dyn Fn(Expr) -> Result<Known, Error>,
) -> Result<Vec<Implication>, Error> {
    let mut out = Vec::new();
    for (key, other) in [(left, right), (right, left)] {
        if known(other)?.zero() {
            out.push(Implication {
                key,
                known: Known::bits(FactBits::NONZERO),
                exact: true,
            });
        }
    }
    Ok(out)
}

/// Equal values have the same facts.
fn equal(
    left: Expr,
    right: Expr,
    known: &dyn Fn(Expr) -> Result<Known, Error>,
) -> Result<Vec<Implication>, Error> {
    let mut out = Vec::new();
    for (key, other) in [(left, right), (right, left)] {
        let facts = known(other)?;
        out.push(Implication {
            key,
            known: facts,
            exact: facts.zero(),
        });
    }
    Ok(out)
}

/// `low < high` (strict) or `low <= high`.
///
/// Whatever order is used on complex numbers (Mathlib's `ComplexOrder`, or
/// order on the reals only), a finite value compared with a real one is
/// real. Signs pass through the order: `low <= high <= 0` makes `low`
/// nonpositive, and strictness or a negative `high` makes it negative.
fn order(
    low: Expr,
    high: Expr,
    strict: bool,
    known: &dyn Fn(Expr) -> Result<Known, Error>,
) -> Result<Vec<Implication>, Error> {
    let (below, above) = (known(low)?, known(high)?);
    let mut out = Vec::new();
    let mut facts = Known::default();
    if above.real() && below.finite() {
        facts.standard |= verin_kernel::StandardDomain::REALS;
    }
    if above.nonpositive() {
        facts.bits |= FactBits::NONPOSITIVE;
        if strict || above.negative() {
            facts.bits |= FactBits::NEGATIVE;
        }
    }
    if facts != Known::default() {
        out.push(Implication {
            key: low,
            known: facts,
            exact: above.zero() && below.finite(),
        });
    }
    let mut facts = Known::default();
    if below.real() && above.finite() {
        facts.standard |= verin_kernel::StandardDomain::REALS;
    }
    if below.nonnegative() {
        facts.bits |= FactBits::NONNEGATIVE;
        if strict || below.positive() {
            facts.bits |= FactBits::POSITIVE;
        }
    }
    if facts != Known::default() {
        out.push(Implication {
            key: high,
            known: facts,
            exact: below.zero() && above.finite(),
        });
    }
    Ok(out)
}
