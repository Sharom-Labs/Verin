//! The heads a limit's answer is built from (names proposed):
//!
//! - `limit(e, x, to)` and `limit(e, x, to, side)`: the unevaluated limit,
//!   the answer when no method decides it, an operation's unevaluated
//!   result (so `is_complete()` is false); `side` is `1` (from the right)
//!   or `-1` (from the left), absent for both sides;
//! - `no_limit(e, x, to[, side], evidence)`: the limit is proved not to
//!   exist; a decided answer, so complete;
//! - `one_sided_limits(left, right)` and `oscillation_bounds(low, high)`:
//!   the evidence.

use verin_kernel::{
    Ctx, Decorations, Error, ErrorKind, Expr, FunctionDescriptor, FunctionId, FunctionProperties,
    Integer, PropertyValue, RegistrationError, RegistryBuilder,
};
use verin_rewriting::UNEVALUATED_OPERATION;

use super::outcome::Evidence;
use crate::series::point::Side;

pub const LIMIT: &str = "limit";
pub const NO_LIMIT: &str = "no_limit";
pub const ONE_SIDED_LIMITS: &str = "one_sided_limits";
pub const OSCILLATION_BOUNDS: &str = "oscillation_bounds";

fn plain(
    builder: &mut RegistryBuilder,
    name: &str,
    arity: Option<u32>,
) -> Result<FunctionId, RegistrationError> {
    builder.function(FunctionDescriptor {
        name: name.into(),
        decorations: Decorations::default(),
        arity,
        properties: FunctionProperties::default(),
        construct: None,
        facts: None,
    })
}

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    let limit = plain(builder, LIMIT, None)?;
    let key = builder.property_key(UNEVALUATED_OPERATION);
    builder.function_property(limit, key, PropertyValue::Flag(true))?;
    plain(builder, NO_LIMIT, None)?;
    plain(builder, ONE_SIDED_LIMITS, Some(2))?;
    plain(builder, OSCILLATION_BOUNDS, Some(2))?;
    Ok(())
}

fn function(ctx: &Ctx<'_>, name: &str) -> Result<FunctionId, Error> {
    ctx.registry().function(name).ok_or_else(|| {
        Error::new(
            ErrorKind::Internal,
            format!("internal error: the head '{name}' is not registered; please report this bug"),
        )
    })
}

/// The arguments naming the problem: `e, x, to` and the side code unless
/// both sides.
fn problem(ctx: &Ctx<'_>, e: Expr, x: Expr, to: Expr, side: Side) -> Result<Vec<Expr>, Error> {
    let mut arguments = vec![e, x, to];
    if side != Side::Both {
        arguments.push(ctx.integer(Integer::from_i64(side.code()))?);
    }
    Ok(arguments)
}

/// `limit(e, x, to[, side])`.
pub(crate) fn unevaluated(
    ctx: &Ctx<'_>,
    e: Expr,
    x: Expr,
    to: Expr,
    side: Side,
) -> Result<Expr, Error> {
    let arguments = problem(ctx, e, x, to, side)?;
    ctx.construct(function(ctx, LIMIT)?, &arguments)
}

/// `no_limit(e, x, to[, side], evidence)`.
pub(crate) fn no_limit(
    ctx: &Ctx<'_>,
    e: Expr,
    x: Expr,
    to: Expr,
    side: Side,
    evidence: &Evidence,
) -> Result<Expr, Error> {
    let mut arguments = problem(ctx, e, x, to, side)?;
    arguments.push(match evidence {
        Evidence::OneSided { left, right } => {
            ctx.construct(function(ctx, ONE_SIDED_LIMITS)?, &[*left, *right])?
        }
        Evidence::Oscillation { low, high } => {
            ctx.construct(function(ctx, OSCILLATION_BOUNDS)?, &[*low, *high])?
        }
    });
    ctx.construct(function(ctx, NO_LIMIT)?, &arguments)
}
