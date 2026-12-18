//! The public Rust API: typed methods on [`Ctx`] that call through the
//! dispatch table. Everything under `generated/` is written by
//! `just generate` from `verin-declarations`; this file is the only
//! hand-written part.
//!
//! The mapping is mechanical: `e.simplify()` in Python is
//! `ctx.simplify(e, SimplifyOptions { ..Default::default() })?` here, and
//! `e.simplify.lazy()` is `ctx.lazy().simplify(e, options)?`. Each area's
//! operations are an extension trait on `Ctx` (`SimplificationOperations`),
//! because `Ctx` lives in the kernel; `use verin_api::*` brings them all in.
//!
//! Depends on the kernel only, so this crate costs the same at 100
//! operations or 10,000.

// Generated code is not reformatted. It spells out every default, even where
// `#[derive(Default)]` would do, and converts values with uniform closures.
#[rustfmt::skip]
#[allow(clippy::derivable_impls, clippy::redundant_closure)]
mod generated;

mod call_budget;
mod evaluation;
mod incomplete;
mod retry;
#[rustfmt::skip]
#[path = "generated/services.rs"]
mod services;
#[doc(hidden)]
pub use evaluation::evaluate_outcome;
pub use services::*;

pub use call_budget::{
    CallBudget, CallOutcome, CallResultKind, capture_interrupt, defer_operation, run_intrinsic,
    run_observing_operation, run_operation,
};
#[doc(hidden)]
pub use call_budget::{RESUME_BUDGETED as BUDGETED_PENDING_OPERATION, pending_budget_source};
pub use incomplete::{TruthCompleteness, incomplete_error, register_incomplete_calls};
pub use retry::{evaluate_incomplete, retry_incomplete};
pub use verin_kernel::{IncompletePart, Report, ReportEvidence, ReportStep};

use std::collections::HashMap;
use std::sync::OnceLock;

use verin_kernel::{Certificate, Ctx, Error, ErrorKind, Expr, Integer, OperationId, Truth, Value};

pub use generated::*;
mod inputs;
pub use inputs::{ExpressionOrTuple, MatrixInput, RingNames, RingValues};

/// Every declared operation name, for `RegistryBuilder::finish`.
pub fn declared_operations() -> Vec<&'static str> {
    generated::OPERATION_NAMES
        .iter()
        .flat_map(|names| names.iter().copied())
        .collect()
}

/// The declared operations whose calls may be answered from a result
/// cache, for `RegistryBuilder::cacheable`.
pub fn cacheable_operations() -> Vec<&'static str> {
    generated::CACHEABLE_OPERATIONS
        .iter()
        .flat_map(|names| names.iter().copied())
        .collect()
}

/// A parameter's declared type, as bindings see it (mirrors the
/// declarations' `Type`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParameterType {
    UnitTarget,
    PatternMatch,
    DecimalLiteral,
    FloatInput,
    RingNames,
    RingValues,
    MatrixInput,
    ExpressionOrTuple,
    Expression,
    Condition,
    Bool,
    Truth,
    Integer,
    Text,
    Certificate,
    Nothing,
    List(&'static ParameterType),
    Optional(&'static ParameterType),
    /// Pairs "from: to", as a list of two-item lists.
    Mapping(&'static ParameterType, &'static ParameterType),
    Choice(&'static [&'static str]),
    Budget,
    Cost,
}

pub use verin_kernel::{Budget, Cost};

/// An operation's name and its parameters' declared types, in order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OperationSignature {
    pub name: &'static str,
    pub parameters: &'static [ParameterType],
    pub pending_class: PendingClass,
    pub result: CallResultKind,
}

/// The concrete binding class promised before a deferred result is known.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PendingClass {
    Expression,
    Matrix,
    Solution,
}

/// The declared signature of the operation `name`, if it is declared.
pub fn operation_signature(name: &str) -> Option<&'static OperationSignature> {
    static BY_NAME: OnceLock<HashMap<&'static str, &'static OperationSignature>> = OnceLock::new();
    BY_NAME
        .get_or_init(|| {
            generated::OPERATION_SIGNATURES
                .iter()
                .flat_map(|signatures| signatures.iter())
                .map(|signature| (signature.name, signature))
                .collect()
        })
        .get(name)
        .copied()
}

/// The lazy forms: `ctx.lazy().simplify(e, options)` returns a pending
/// value instead of computing it.
pub trait LazyCalls<'w> {
    fn lazy(&self) -> Lazy<'_, 'w>;
}

impl<'w> LazyCalls<'w> for Ctx<'w> {
    fn lazy(&self) -> Lazy<'_, 'w> {
        Lazy { ctx: self }
    }
}

/// Returned by [`LazyCalls::lazy`]; its methods are the generated lazy forms.
pub struct Lazy<'c, 'w> {
    ctx: &'c Ctx<'w>,
}

/// An operation's identifier, resolved by exact name on first use.
///
/// Identifiers belong to a registry, so the cache remembers which registry
/// it resolved against and looks the name up again for any other one.
struct OperationCache {
    name: &'static str,
    resolved: OnceLock<(u64, OperationId)>,
}

impl OperationCache {
    const fn new(name: &'static str) -> OperationCache {
        OperationCache {
            name,
            resolved: OnceLock::new(),
        }
    }

    fn resolve(&self, ctx: &Ctx<'_>) -> Result<OperationId, Error> {
        // Keyed on the registry's process-unique id, never its address: a
        // dropped registry's address can be reused by a new one.
        let registry = ctx.registry().id();
        if let Some((cached, id)) = self.resolved.get()
            && *cached == registry
        {
            return Ok(*id);
        }
        let id = ctx.operation(self.name).ok_or_else(|| {
            Error::new(
                ErrorKind::Internal,
                format!("operation `{}` is declared but not registered; was the engine set up by `verin`?", self.name),
            )
        })?;
        let _ = self.resolved.set((registry, id));
        Ok(id)
    }
}

/// Creates a pending value that computes `operation` with the current settings.
#[allow(dead_code)]
fn lazy_call(
    ctx: &impl TypedCall,
    operation: &OperationCache,
    arguments: Vec<Value>,
    budget: CallBudget,
) -> Result<Expr, Error> {
    ctx.typed_defer(operation, &arguments, budget)
}

trait TypedCall {
    fn typed_defer(
        &self,
        operation: &OperationCache,
        arguments: &[Value],
        budget: CallBudget,
    ) -> Result<Expr, Error>;

    fn typed_call(
        &self,
        operation: &OperationCache,
        arguments: &[Value],
        budget: CallBudget,
        kind: CallResultKind,
    ) -> Result<Value, Error>;
}

impl TypedCall for Ctx<'_> {
    fn typed_defer(
        &self,
        operation: &OperationCache,
        arguments: &[Value],
        budget: CallBudget,
    ) -> Result<Expr, Error> {
        call_budget::defer_with(self, operation.resolve(self)?, arguments, budget, || {})
    }

    fn typed_call(
        &self,
        operation: &OperationCache,
        arguments: &[Value],
        budget: CallBudget,
        kind: CallResultKind,
    ) -> Result<Value, Error> {
        run_operation(self, operation.resolve(self)?, arguments, budget)?.into_typed(self, kind)
    }
}

impl TypedCall for Resumable<'_, '_> {
    fn typed_defer(
        &self,
        operation: &OperationCache,
        arguments: &[Value],
        budget: CallBudget,
    ) -> Result<Expr, Error> {
        let id = operation.resolve(self)?;
        call_budget::defer_with(self, id, arguments, budget, || {
            (self.interrupted)(id, arguments)
        })
    }

    fn typed_call(
        &self,
        operation: &OperationCache,
        arguments: &[Value],
        budget: CallBudget,
        kind: CallResultKind,
    ) -> Result<Value, Error> {
        self.operation_outcome(operation.resolve(self)?, arguments, budget)?
            .into_typed(self, kind)
    }
}

/// Shared creation path for generated bindings. Domain-specific checks and
/// facts are owned by the area that registers the corresponding hook.
#[doc(hidden)]
pub fn deferred_call(
    ctx: &Ctx<'_>,
    operation: OperationId,
    arguments: Vec<Value>,
) -> Result<Expr, Error> {
    defer_operation(ctx, operation, arguments, Default::default())
}

fn eager_scalar_exp(ctx: &Ctx<'_>, operation: OperationId, args: &[Value]) -> Result<bool, Error> {
    // Scalar exp is eager, unlike the matrix operation of the same name.
    if ctx.registry().operation_name(operation) == "exp"
        && let [Value::Expr(e)] = args
    {
        return Ok(ctx.facts(*e)?.domain.shape.is_none());
    }
    Ok(false)
}

// Result conversions. An implementation that returns the wrong kind of value
// broke its declaration: a bug in Verin. Some are unused until an operation
// returns that type.

fn mismatch(operation: &str, expected: &str, value: &Value) -> Error {
    Error::new(
        ErrorKind::Internal,
        format!("operation `{operation}` returned {value:?}, but declares {expected}"),
    )
}

#[allow(dead_code)]
fn into_expression(operation: &str, value: Value) -> Result<Expr, Error> {
    match value {
        Value::Expr(e) => Ok(e),
        other => Err(mismatch(operation, "an expression", &other)),
    }
}

#[allow(dead_code)]
fn into_bool(operation: &str, value: Value) -> Result<bool, Error> {
    match value {
        Value::Bool(b) => Ok(b),
        other => Err(mismatch(operation, "a bool", &other)),
    }
}

#[allow(dead_code)]
fn into_truth(operation: &str, value: Value) -> Result<Truth, Error> {
    match value {
        Value::Truth(t) => Ok(t),
        other => Err(mismatch(operation, "a truth value", &other)),
    }
}

#[allow(dead_code)]
fn into_text(operation: &str, value: Value) -> Result<String, Error> {
    match value {
        Value::Text(text) => Ok(text),
        other => Err(mismatch(operation, "text", &other)),
    }
}

#[allow(dead_code)]
fn into_certificate(operation: &str, value: Value) -> Result<Certificate, Error> {
    match value {
        Value::Certificate(certificate) => Ok(*certificate),
        other => Err(mismatch(operation, "a certificate", &other)),
    }
}

#[allow(dead_code)]
fn into_nothing(operation: &str, value: Value) -> Result<(), Error> {
    match value {
        Value::Nothing => Ok(()),
        other => Err(mismatch(operation, "nothing", &other)),
    }
}

#[allow(dead_code)]
fn into_integer(operation: &str, value: Value) -> Result<Integer, Error> {
    match value {
        Value::Integer(integer) => Ok(integer),
        other => Err(mismatch(operation, "an integer", &other)),
    }
}

#[allow(dead_code)]
fn into_list(operation: &str, value: Value) -> Result<Vec<Value>, Error> {
    match value {
        Value::List(items) => Ok(items),
        other => Err(mismatch(operation, "a list", &other)),
    }
}

/// Binding adapter for the generated operations. Dispatch is unchanged;
/// only on interruption does the session need to keep the typed call's
/// fully converted arguments. No borrowed host memory escapes the call.
#[doc(hidden)]
pub struct Resumable<'c, 'w> {
    pub ctx: &'c Ctx<'w>,
    pub interrupted: &'c dyn Fn(OperationId, &[Value]),
}

impl<'w> std::ops::Deref for Resumable<'_, 'w> {
    type Target = Ctx<'w>;
    fn deref(&self) -> &Self::Target {
        self.ctx
    }
}

impl Resumable<'_, '_> {
    #[doc(hidden)]
    pub fn operation_outcome(
        &self,
        operation: OperationId,
        arguments: &[Value],
        budget: CallBudget,
    ) -> Result<CallOutcome, Error> {
        let outcome = run_operation(self.ctx, operation, arguments, budget)?;
        if matches!(outcome, CallOutcome::Incomplete(_)) {
            (self.interrupted)(operation, arguments);
        }
        Ok(outcome)
    }

    pub fn call(&self, operation: OperationId, arguments: &[Value]) -> Result<Value, Error> {
        let result = self.ctx.call(operation, arguments);
        if matches!(
            &result,
            Err(Error {
                kind: ErrorKind::Interrupted { .. },
                ..
            })
        ) {
            (self.interrupted)(operation, arguments);
        }
        result
    }
}
