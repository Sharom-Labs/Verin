//! Resource caps for a single operation. These are dispatch metadata, not
//! mathematical arguments, so a different cap can reuse a cache checkpoint.

use std::time::Duration;

use verin_execution::InterruptKind;
use verin_kernel::{
    Ctx, Error, ErrorKind, Expr, FactBits, FactValue, Integer, OperationId, PendingSpec, Value,
};

use crate::incomplete::{Resource, interrupted_call};

/// Caps in addition to the enclosing scope's resource limits. `None` leaves
/// that resource governed by the scope; zero is an explicit cap.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CallBudget {
    pub time: Option<Duration>,
    /// Process memory cap, in bytes.
    pub memory: Option<u64>,
}

impl CallBudget {
    /// Decode the shared binding representation: a list of name/value pairs.
    /// Time is an exact integer count of nanoseconds; memory is in bytes.
    /// This does not invoke an operation or charge its budget.
    #[doc(hidden)]
    pub fn from_value(value: &verin_kernel::Value) -> Result<Self, verin_kernel::Error> {
        use verin_kernel::{Error, ErrorKind, Value};

        fn invalid() -> Error {
            Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "budget".into(),
                },
                "pass a nonnegative time duration and/or a memory limit in bytes as budget",
            )
        }

        let mut budget = Self::default();
        let entries = match value {
            Value::Nothing => return Ok(budget),
            Value::List(entries) => entries,
            _ => return Err(invalid()),
        };
        for entry in entries {
            let Value::List(pair) = entry else {
                return Err(invalid());
            };
            let [Value::Text(key), Value::Integer(limit)] = pair.as_slice() else {
                return Err(invalid());
            };
            let limit = limit.to_i128().filter(|n| *n >= 0).ok_or_else(invalid)?;
            match key.as_str() {
                "time" if budget.time.is_none() => {
                    let seconds = u64::try_from(limit / 1_000_000_000).map_err(|_| invalid())?;
                    budget.time = Some(Duration::new(seconds, (limit % 1_000_000_000) as u32));
                }
                "memory" if budget.memory.is_none() => {
                    budget.memory = Some(u64::try_from(limit).map_err(|_| invalid())?);
                }
                _ => return Err(invalid()),
            }
        }
        Ok(budget)
    }
}

/// The raw outcome shared by typed and dynamic binding calls. The operation
/// signature determines how a typed binding transports an incomplete call.
#[doc(hidden)]
pub enum CallOutcome {
    Value(Value),
    Incomplete(Expr),
}

/// How the declaration transports an incomplete outcome in the typed API.
#[doc(hidden)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallResultKind {
    Expression,
    Truth,
    Other,
}

impl CallOutcome {
    #[doc(hidden)]
    pub fn into_typed(self, ctx: &Ctx<'_>, kind: CallResultKind) -> Result<Value, Error> {
        Ok(match self {
            Self::Value(value) => value,
            Self::Incomplete(part) => match kind {
                CallResultKind::Expression => Value::Expr(part),
                CallResultKind::Truth => Value::Truth(verin_kernel::Truth::UnknownWith(part)),
                CallResultKind::Other => {
                    return Err(crate::incomplete::incomplete_error(ctx, part)?);
                }
            },
        })
    }
}

/// Applies resource controls around the original dispatch, leaving its value
/// and settings key unchanged so the operation can reuse its checkpoint.
#[doc(hidden)]
pub fn run_operation(
    ctx: &Ctx<'_>,
    operation: OperationId,
    args: &[Value],
    budget: CallBudget,
) -> Result<CallOutcome, Error> {
    run_intrinsic(
        ctx,
        ctx.registry().operation_name(operation),
        args,
        budget,
        |inner| inner.call(operation, args),
    )
}

/// Dispatch a declared public call. Conditional deferral precedes operand
/// observation: building a definite integral must not force its integrand.
#[doc(hidden)]
pub fn run_declared_operation(
    ctx: &Ctx<'_>,
    operation: OperationId,
    args: &[Value],
    budget: CallBudget,
) -> Result<CallOutcome, Error> {
    if crate::generated::deferring_option(ctx.registry().operation_name(operation))
        .and_then(|index| args.get(index))
        .is_some_and(|value| !matches!(value, Value::Nothing))
    {
        defer_outcome(ctx, operation, args, budget)
    } else {
        run_observing_operation(ctx, operation, args, budget)
    }
}

/// Like [`run_operation`], observing lazy operands through the normal rules.
#[doc(hidden)]
pub fn run_observing_operation(
    ctx: &Ctx<'_>,
    operation: OperationId,
    args: &[Value],
    budget: CallBudget,
) -> Result<CallOutcome, Error> {
    run_intrinsic(
        ctx,
        ctx.registry().operation_name(operation),
        args,
        budget,
        |inner| {
            // Borrow the original list, including mapping rows, if
            // observation would leave it intact. Otherwise let normal
            // observation decide what to force and which errors to report.
            if already_observed(inner, args) {
                inner.call(operation, args)
            } else {
                inner.call_observing(operation, args.to_vec())
            }
        },
    )
}

fn already_observed(ctx: &Ctx<'_>, args: &[Value]) -> bool {
    args.iter().all(|arg| match arg {
        Value::Expr(e) => ctx
            .facts(*e)
            .is_ok_and(|f| f.bits.0 & FactBits::HAS_PENDING == 0),
        Value::List(values) => already_observed(ctx, values),
        _ => true,
    })
}

/// Shared resource handling for a fixed constructor outside the declaration
/// table. Only registered inert heads may be used here.
#[doc(hidden)]
pub fn run_intrinsic(
    ctx: &Ctx<'_>,
    name: &str,
    args: &[Value],
    budget: CallBudget,
    body: impl FnOnce(&Ctx<'_>) -> Result<Value, Error>,
) -> Result<CallOutcome, Error> {
    let result = ctx.with_call_budget(budget.time, budget.memory, |inner| {
        inner.check()?;
        body(inner)
    });
    capture_interrupt(ctx, name, args, result)
}

/// Convert a resource interruption reported by a worker back on the caller.
#[doc(hidden)]
pub fn capture_interrupt(
    ctx: &Ctx<'_>,
    name: &str,
    args: &[Value],
    result: Result<Value, Error>,
) -> Result<CallOutcome, Error> {
    match result {
        Ok(value) => Ok(CallOutcome::Value(value)),
        Err(Error {
            kind: ErrorKind::Incomplete { expression, .. },
            ..
        }) => Ok(CallOutcome::Incomplete(expression)),
        Err(error) => {
            let Some(resource) = resource_stop(&error) else {
                return Err(error);
            };
            interrupted_call(ctx, name, args, resource).map(CallOutcome::Incomplete)
        }
    }
}

fn resource_stop(error: &Error) -> Option<Resource> {
    let ErrorKind::Interrupted { interrupt, .. } = &error.kind else {
        return None;
    };
    match interrupt.kind {
        InterruptKind::TimeLimit { .. } => Some(Resource::Time),
        InterruptKind::MemoryLimit { .. } | InterruptKind::EngineMemoryLimit { .. } => {
            Some(Resource::Memory)
        }
        InterruptKind::StackLimit | InterruptKind::Cancelled => None,
    }
}

/// A private dispatch target for pending calls that carry explicit caps.
/// Keeping caps in the pending specification distinguishes pending values
/// without putting them in the original operation's cache key.
pub const RESUME_BUDGETED: &str = "_verin_budgeted_pending";

#[doc(hidden)]
pub fn defer_operation(
    ctx: &Ctx<'_>,
    operation: OperationId,
    args: Vec<Value>,
    budget: CallBudget,
) -> Result<Expr, Error> {
    defer_borrowed_operation(ctx, operation, &args, budget)
}

/// Shared deferred dispatch for bindings with inline argument storage.
#[doc(hidden)]
pub fn defer_borrowed_operation(
    ctx: &Ctx<'_>,
    operation: OperationId,
    args: &[Value],
    budget: CallBudget,
) -> Result<Expr, Error> {
    defer_with(ctx, operation, args, budget, || {})
}

pub(crate) fn defer_with(
    ctx: &Ctx<'_>,
    operation: OperationId,
    args: &[Value],
    budget: CallBudget,
    interrupted: impl FnOnce(),
) -> Result<Expr, Error> {
    let name = ctx.registry().operation_name(operation);
    match defer_outcome(ctx, operation, args, budget)? {
        CallOutcome::Incomplete(part) => {
            interrupted();
            Ok(part)
        }
        CallOutcome::Value(value) => crate::into_expression(name, value),
    }
}

fn defer_outcome(
    ctx: &Ctx<'_>,
    operation: OperationId,
    args: &[Value],
    budget: CallBudget,
) -> Result<CallOutcome, Error> {
    if crate::eager_scalar_exp(ctx, operation, args)? {
        run_operation(ctx, operation, args, budget)
    } else {
        let result = create_pending(ctx, operation, args, budget).map(Value::Expr);
        capture_interrupt(ctx, ctx.registry().operation_name(operation), args, result)
    }
}

fn create_pending(
    ctx: &Ctx<'_>,
    operation: OperationId,
    args: &[Value],
    budget: CallBudget,
) -> Result<Expr, Error> {
    let original = ctx.defer_borrowed(operation, args)?;
    if budget == CallBudget::default() {
        return Ok(original);
    }
    let mut facts = ctx.facts(original)?.into_owned();
    let slot = ctx
        .fact_slot(BUDGET_SOURCE)
        .ok_or_else(|| pending_error("missing source slot"))?;
    facts.slots.push((slot, FactValue(original.to_bits())));
    let mut limits = Vec::new();
    let pair = |key: &str, value: i128| {
        Value::List(vec![
            Value::Text(key.into()),
            Value::Integer(Integer::from_i128(value)),
        ])
    };
    if let Some(time) = budget.time {
        limits.push(pair("time", time.as_nanos() as i128));
    }
    if let Some(memory) = budget.memory {
        limits.push(pair("memory", i128::from(memory)));
    }
    let operation = ctx
        .operation(RESUME_BUDGETED)
        .ok_or_else(|| pending_error("missing registry entry"))?;
    let payload = verin_incomplete::resume_payload(ctx, args)?;
    ctx.pending(PendingSpec {
        operation,
        arguments: vec![
            Value::Expr(original),
            Value::List(limits),
            Value::Expr(payload),
        ],
        settings: ctx.settings().clone(),
        facts,
    })
}

pub(crate) const BUDGET_SOURCE: &str = "budget.source";

/// The original invocation behind one budgeted pending call. The source
/// keeps its captured result settings but runs with the retry's scope caps.
#[doc(hidden)]
pub fn pending_budget_source(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    if let Some(slot) = ctx.fact_slot(BUDGET_SOURCE)
        && let Some(operation) = ctx.operation(RESUME_BUDGETED)
        && ctx.pending_operation(e)? == Some(operation)
        && let Some((_, source)) = ctx.facts(e)?.slots.iter().find(|(id, _)| *id == slot)
    {
        return Ok(Expr::from_bits(source.0));
    }
    Ok(e)
}

pub(crate) fn pending_body(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(source), budget, Value::Expr(payload)] = args else {
        return Err(pending_error("invalid arguments"));
    };
    let budget = CallBudget::from_value(budget)?;
    ctx.with_call_budget(budget.time, budget.memory, |inner| {
        inner.check()?;
        inner.force_tree(*source).map(Value::Expr)
    })
    .map_err(|error| {
        // Keep stopped work on the error path so it cannot be memoized.
        // The enclosing binding can still expose the diagnostic as a value.
        let Some(resource) = resource_stop(&error) else {
            return error;
        };
        if ctx.check().is_err() {
            return error;
        }
        let Ok(Some(id)) = ctx.pending_operation(*source) else {
            return error;
        };
        let arguments = verin_incomplete::read_resume(ctx, *payload).ok().flatten();
        let name = ctx.registry().operation_name(id);
        let part = match arguments {
            Some(arguments) => interrupted_call(ctx, name, &arguments, resource),
            None => {
                // Keep unavailable inputs marked; do not apply defaults or
                // observe an operand outside the original budget.
                let visible = crate::incomplete::diagnostic_input(ctx, &Value::Expr(*source));
                visible.and_then(|value| {
                    verin_incomplete::build(ctx, resource, name, &[value, *payload])
                })
            }
        };
        part.and_then(|part| crate::incomplete_error(ctx, part))
            .unwrap_or(error)
    })
}

fn pending_error(message: &str) -> Error {
    Error::new(
        ErrorKind::Internal,
        format!("budgeted pending call: {message}"),
    )
}
