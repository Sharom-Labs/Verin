//! Build an inert, printable expression for an interrupted operation. It
//! describes the original invocation without evaluating any of its inputs.

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, Integer, PropertyValue, RegistrationError,
    RegistryBuilder, Truth, Value,
};

pub(crate) use verin_incomplete::Reason as Resource;
const TIME: &str = "time_limit";
const MEMORY: &str = "memory_limit";

/// Registers the inert expression heads used by the shared dispatch path.
#[doc(hidden)]
pub fn register_incomplete_calls(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    verin_kernel::register_incomplete_best(
        builder,
        "simplify",
        "call again with a larger limit to continue simplifying",
    )?;
    builder.fact_slot(verin_kernel::FactSlotDescriptor {
        name: crate::call_budget::BUDGET_SOURCE.into(),
        hook: |_, _| Ok(None),
    })?;
    builder.operation_with_structural_query(
        crate::call_budget::RESUME_BUDGETED,
        crate::call_budget::pending_body,
    )?;
    verin_incomplete::register(builder)
}

pub(crate) fn interrupted_call(
    ctx: &Ctx<'_>,
    name: &str,
    arguments: &[Value],
    resource: Resource,
) -> Result<Expr, Error> {
    if name == "simplify"
        && let Some(Value::Expr(expression)) = arguments.first()
    {
        let best = input_expression(ctx, *expression)?;
        return verin_incomplete::simplify(ctx, resource, best, arguments);
    }
    let mut inputs = arguments
        .iter()
        .map(|value| input(ctx, value))
        .collect::<Result<Vec<_>, _>>()?;
    // These legacy markers already carry an unambiguous typed invocation.
    if !matches!(name, "factor" | "integrate" | "rational" | "evaluate")
        && let Some(signature) = crate::operation_signature(name)
        && compact_arguments(ctx, signature.parameters, &inputs)?.as_deref() != Some(arguments)
    {
        inputs.push(verin_incomplete::resume_payload(ctx, arguments)?);
    }
    verin_incomplete::build(ctx, resource, name, &inputs)
}

/// Read the readable invocation wherever the declaration distinguishes
/// the value types. Ambiguous inputs use the explicitly tagged payload.
pub(crate) fn compact_arguments(
    ctx: &Ctx<'_>,
    types: &[crate::ParameterType],
    inputs: &[Expr],
) -> Result<Option<Vec<Value>>, Error> {
    if types.len() != inputs.len() {
        return Ok(None);
    }
    types
        .iter()
        .zip(inputs)
        .map(|(&kind, &e)| compact_argument(ctx, kind, e))
        .collect()
}

fn compact_argument(
    ctx: &Ctx<'_>,
    kind: crate::ParameterType,
    e: Expr,
) -> Result<Option<Value>, Error> {
    use crate::ParameterType as T;
    use verin_kernel::NodeView;
    match kind {
        T::Expression | T::Condition => Ok(Some(Value::Expr(e))),
        T::Text | T::Choice(_) => Ok(verin_incomplete::read_text(ctx, e)?.map(Value::Text)),
        T::Integer | T::Bool => Ok(match ctx.view(e)? {
            NodeView::Integer(n) if kind == T::Integer => Some(Value::Integer(n.clone())),
            NodeView::Integer(n) => match n.to_i64() {
                Some(0) => Some(Value::Bool(false)),
                Some(1) => Some(Value::Bool(true)),
                _ => None,
            },
            _ => None,
        }),
        T::Optional(inner) => match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments: [],
            } if function == BuiltinFunction::Tuple.id() => Ok(Some(Value::Nothing)),
            _ => compact_argument(ctx, *inner, e),
        },
        T::List(inner) => match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Tuple.id() => arguments
                .iter()
                .map(|&e| compact_argument(ctx, *inner, e))
                .collect::<Result<Option<Vec<_>>, _>>()
                .map(|items| items.map(Value::List)),
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}

/// A diagnostic is data, not another observation of the stopped plan.
/// Keep actual inputs wherever that cannot reach pending work.
fn input_expression(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    describe_pending(ctx, e, &mut 32)
}

fn describe_pending(ctx: &Ctx<'_>, e: Expr, remaining: &mut usize) -> Result<Expr, Error> {
    use verin_kernel::{FactBits, NodeView};
    if !ctx.facts(e)?.bits.contains(FactBits::HAS_PENDING) {
        return Ok(e);
    }
    if let Some(id) = ctx.pending_operation(crate::pending_budget_source(ctx, e)?)? {
        return verin_incomplete::build(
            ctx,
            Resource::Interrupted,
            ctx.registry().operation_name(id),
            &[],
        );
    }
    if *remaining == 0 {
        return verin_incomplete::build(ctx, Resource::Interrupted, "expression", &[]);
    }
    *remaining -= 1;
    let (name, children) = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } => {
            let name = ctx
                .registry()
                .function_descriptor(function)
                .map_or("call", |f| f.name.as_str());
            (name, arguments.to_vec())
        }
        NodeView::Guarded { value, conditions } => (
            "guarded",
            std::iter::once(value)
                .chain(conditions.iter().copied())
                .collect(),
        ),
        NodeView::Apply { head, arguments } => (
            "apply",
            std::iter::once(head)
                .chain(arguments.iter().copied())
                .collect(),
        ),
        NodeView::Lambda { body, .. } => ("lambda", vec![body]),
        _ => ("expression", Vec::new()),
    };
    let children = children
        .into_iter()
        .map(|e| describe_pending(ctx, e, remaining))
        .collect::<Result<Vec<_>, _>>()?;
    verin_incomplete::build(ctx, Resource::Interrupted, name, &children)
}

pub(crate) fn diagnostic_input(ctx: &Ctx<'_>, value: &Value) -> Result<Expr, Error> {
    input(ctx, value)
}

fn input(ctx: &Ctx<'_>, value: &Value) -> Result<Expr, Error> {
    let number = |value: i64| ctx.integer(Integer::from_i64(value));
    let tuple = |items: &[Expr]| ctx.construct(BuiltinFunction::Tuple.id(), items);
    match value {
        Value::Expr(expression) => input_expression(ctx, *expression),
        Value::Integer(value) => ctx.integer(value.clone()),
        Value::Text(text) => verin_incomplete::text(ctx, text),
        Value::Bool(value) => number(i64::from(*value)),
        Value::Truth(Truth::True) => number(1),
        Value::Truth(Truth::False) => number(0),
        Value::Truth(Truth::Unknown) => tuple(&[]),
        Value::Truth(Truth::UnknownWith(part)) => input_expression(ctx, *part),
        Value::List(items) => tuple(
            &items
                .iter()
                .map(|item| input(ctx, item))
                .collect::<Result<Vec<_>, _>>()?,
        ),
        Value::Certificate(certificate) => tuple(&[input_expression(ctx, certificate.claim)?]),
        // An opaque callback cannot be embedded in an expression. This
        // representation is diagnostic, never used as the cache/resume key.
        Value::Nothing | Value::CostFunction(_) => tuple(&[]),
    }
}

/// Observes resource diagnostics on a typed truth answer without turning
/// an undecided answer into a Boolean.
pub trait TruthCompleteness {
    fn is_complete(&self) -> bool;
    fn incomplete_parts(&self, ctx: &Ctx<'_>) -> Result<Vec<verin_kernel::IncompletePart>, Error>;
    fn describe(&self, ctx: &Ctx<'_>) -> Result<String, Error>;
}

impl TruthCompleteness for Truth {
    fn is_complete(&self) -> bool {
        !matches!(self, Self::UnknownWith(_))
    }

    fn incomplete_parts(&self, ctx: &Ctx<'_>) -> Result<Vec<verin_kernel::IncompletePart>, Error> {
        match self {
            Self::UnknownWith(part) => {
                crate::RewritingOperations::incomplete_parts(ctx, *part, Default::default())
            }
            _ => Ok(Vec::new()),
        }
    }

    fn describe(&self, ctx: &Ctx<'_>) -> Result<String, Error> {
        match self {
            Self::UnknownWith(part) => {
                crate::RewritingOperations::describe(ctx, *part, Default::default())
            }
            _ => Ok(format!("{self:?}")),
        }
    }
}

/// The error carrier for a typed non-expression result.
#[doc(hidden)]
pub fn incomplete_error(ctx: &Ctx<'_>, expression: Expr) -> Result<Error, Error> {
    let verin_kernel::NodeView::Call { function, .. } = ctx.view(expression)? else {
        return Err(Error::new(
            ErrorKind::Internal,
            "an incomplete call must have a head",
        ));
    };
    let property = ctx
        .registry()
        .property_key("unevaluated_operation")
        .and_then(|key| ctx.registry().property(function, key));
    let (reason, hint) = match property {
        Some(PropertyValue::Text(reason)) if reason == TIME => (
            TIME,
            "Try the call again with a larger time budget or scope time limit.",
        ),
        Some(PropertyValue::Text(reason)) if reason == MEMORY => (
            MEMORY,
            "Try the call again with a larger memory budget or scope memory limit.",
        ),
        _ => {
            return Err(Error::new(
                ErrorKind::Internal,
                "an interrupted call must have a resource reason",
            ));
        }
    };
    Ok(Error::new(
        ErrorKind::Incomplete {
            expression,
            parts: vec![verin_kernel::IncompletePart {
                part: expression,
                reason: reason.into(),
                hint: hint.into(),
                attempts: vec![],
            }],
        },
        hint,
    ))
}
