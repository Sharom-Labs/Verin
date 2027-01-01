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

use verin_core_functions::border::keeping;
use verin_kernel::{
    Ctx, Decorations, Error, ErrorKind, Expr, FunctionDescriptor, FunctionId, FunctionProperties,
    Integer, NodeView, PropertyValue, RegistrationError, RegistryBuilder, SymbolBinding, Value,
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
    binds_symbols: Option<SymbolBinding>,
) -> Result<FunctionId, RegistrationError> {
    builder.function(FunctionDescriptor {
        name: name.into(),
        decorations: Decorations::default(),
        arity,
        properties: FunctionProperties {
            binds_symbols,
            ..FunctionProperties::default()
        },
        construct: None,
        facts: None,
    })
}

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    // The variable is bound in the expression, not in the point.
    let binding = |fewest, most| Some(SymbolBinding::Second { fewest, most });
    let limit = builder.function(FunctionDescriptor {
        name: LIMIT.into(),
        decorations: Decorations::default(),
        arity: None,
        properties: FunctionProperties {
            // A guard on the expression being limited may mention the
            // local approach variable.
            // Do not move it outside the held limit.
            keeps_argument_guards: true,
            binds_symbols: binding(3, 4),
            ..Default::default()
        },
        construct: None,
        facts: None,
    })?;
    let key = builder.property_key(UNEVALUATED_OPERATION);
    builder.function_property(limit, key, PropertyValue::Flag(true))?;
    let no_limit = builder.function(FunctionDescriptor {
        name: NO_LIMIT.into(),
        decorations: Decorations::default(),
        arity: None,
        properties: FunctionProperties {
            holds_arguments: true,
            // `no_limit(problem, evidence)` has no variable of its own.
            binds_symbols: binding(4, 5),
            ..Default::default()
        },
        construct: Some(|call| {
            let ctx = call.ctx();
            let [problem, rest @ ..] = call.arguments() else {
                return Ok(verin_kernel::RuleOutcome::Keep);
            };
            let Some((value, names)) = verin_rewriting::binder::names(ctx, *problem)? else {
                return Ok(verin_kernel::RuleOutcome::Keep);
            };
            let mut arguments = vec![value];
            arguments.extend_from_slice(rest);
            let canonical = ctx.construct(call.function(), &arguments)?;
            Ok(verin_kernel::RuleOutcome::Replace(
                verin_rewriting::binder::with_names(ctx, canonical, names)?,
            ))
        }),
        facts: None,
    })?;
    let complete = builder.property_key(verin_rewriting::COMPLETE_OUTCOME);
    builder.function_property(no_limit, complete, PropertyValue::Flag(true))?;
    plain(builder, ONE_SIDED_LIMITS, Some(2), None)?;
    plain(builder, OSCILLATION_BOUNDS, Some(2), None)?;
    builder.operation("no_limit.left", |ctx, args| side_evidence(ctx, args, 0))?;
    builder.operation("no_limit.right", |ctx, args| side_evidence(ctx, args, 1))?;
    builder.operation("no_limit.bounds", |ctx, args| {
        evidence_parts(ctx, args, OSCILLATION_BOUNDS)
    })?;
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

/// Whether `value` contains the whole problem: an unevaluated limit or a
/// proved nonexistence. Its expression is then undefined where the
/// problem's is.
pub(crate) fn states_problem(ctx: &Ctx<'_>, value: Expr) -> Result<bool, Error> {
    Ok(has_head(ctx, value, LIMIT)? || has_head(ctx, value, NO_LIMIT)?)
}

/// Whether `value` is an unevaluated limit.
pub(super) fn is_unevaluated(ctx: &Ctx<'_>, value: Expr) -> Result<bool, Error> {
    has_head(ctx, value, LIMIT)
}

fn has_head(ctx: &Ctx<'_>, value: Expr, name: &str) -> Result<bool, Error> {
    let value = match ctx.view(value)? {
        NodeView::Guarded { value, .. } => value,
        _ => value,
    };
    Ok(match ctx.view(value)? {
        NodeView::Call { function: head, .. } => head == function(ctx, name)?,
        _ => false,
    })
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

fn side_evidence(ctx: &Ctx<'_>, args: &[Value], index: usize) -> Result<Value, Error> {
    let parts = evidence_parts(ctx, args, ONE_SIDED_LIMITS)?;
    Ok(match parts {
        Value::List(mut parts) => parts.swap_remove(index),
        other => other,
    })
}

/// The two parts of evidence of this `kind`, or nothing. They were found
/// where the problem is defined, which `−∞` doesn't say itself.
fn evidence_parts(ctx: &Ctx<'_>, args: &[Value], kind: &str) -> Result<Value, Error> {
    let invalid = || crate::invalid("answer", "expected a NoLimit result with evidence");
    let &[Value::Expr(mut answer)] = args else {
        return Err(invalid());
    };
    if let Some((value, _)) = verin_rewriting::binder::names(ctx, answer)? {
        answer = value;
    }
    let mut guards = Vec::new();
    let (problem, evidence) = loop {
        match ctx.view(answer)? {
            NodeView::Guarded { value, conditions } => {
                guards.extend_from_slice(conditions);
                answer = value;
            }
            NodeView::Call {
                function: head,
                arguments: [problem @ .., evidence],
            } if head == function(ctx, NO_LIMIT)? && matches!(problem.len(), 1 | 3 | 4) => {
                break (problem, *evidence);
            }
            _ => return Err(invalid()),
        }
    };
    let NodeView::Call {
        function: head,
        arguments: parts @ [_, _],
    } = ctx.view(evidence)?
    else {
        return Ok(Value::Nothing);
    };
    if head != function(ctx, kind)? {
        return Ok(Value::Nothing);
    }
    // A sum that oscillates names itself as the problem and binds its index.
    let (stated, variable) = match *problem {
        [e, x, to, ..] => (vec![Value::Expr(e), Value::Expr(to)], Some(x)),
        _ => (Vec::new(), None),
    };
    keeping(ctx, &stated, |ctx, mut input| {
        input.bind(variable.as_slice());
        input.require(guards);
        input.attach_all(ctx, parts)
    })
}
