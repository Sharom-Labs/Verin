//! Build an inert, printable expression for an interrupted operation. It
//! describes the original invocation without evaluating any of its inputs.

use verin_kernel::{
    BuiltinFunction, Ctx, Decorations, Error, ErrorKind, Expr, FunctionDescriptor, FunctionId,
    FunctionProperties, Integer, PropertyValue, RegistrationError, RegistryBuilder, SymbolOptions,
    Truth, Value,
};

const TIME: &str = "time_limit";
const MEMORY: &str = "memory_limit";
const UNCOMPUTED: &str = "uncomputed";

#[derive(Clone, Copy)]
pub(crate) enum Resource {
    Time,
    Memory,
}

impl Resource {
    fn reason(self) -> &'static str {
        match self {
            Self::Time => TIME,
            Self::Memory => MEMORY,
        }
    }
}

/// Registers the inert expression heads used by the shared dispatch path.
#[doc(hidden)]
pub fn register_incomplete_calls(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    verin_kernel::register_incomplete_best(
        builder,
        "simplify",
        "Call again with a larger limit to continue simplifying.",
    )?;
    let key = builder.property_key("unevaluated_operation");
    builder.fact_slot(verin_kernel::FactSlotDescriptor {
        name: crate::call_budget::BUDGET_SOURCE.into(),
        hook: |_, _| Ok(None),
    })?;
    builder.operation_with_structural_query(
        crate::call_budget::RESUME_BUDGETED,
        crate::call_budget::pending_body,
    )?;
    for resource in [Resource::Time, Resource::Memory] {
        let head = register_head(builder, resource.reason(), Some(1))?;
        builder.function_property(head, key, PropertyValue::Text(resource.reason().into()))?;
    }
    register_head(builder, UNCOMPUTED, None)?;
    Ok(())
}

fn register_head(
    builder: &mut RegistryBuilder,
    name: &str,
    arity: Option<u32>,
) -> Result<FunctionId, RegistrationError> {
    builder.function(FunctionDescriptor {
        name: name.into(),
        decorations: Decorations::default(),
        arity,
        properties: FunctionProperties {
            holds_arguments: true,
            keeps_argument_guards: true,
            ..FunctionProperties::default()
        },
        construct: None,
        facts: None,
    })
}

pub(crate) fn interrupted_call(
    ctx: &Ctx<'_>,
    name: &str,
    arguments: &[Value],
    resource: Resource,
) -> Result<Expr, Error> {
    fn lookup(ctx: &Ctx<'_>, name: &str) -> Result<FunctionId, Error> {
        ctx.registry().function(name).ok_or_else(|| {
            Error::new(
                ErrorKind::Internal,
                format!("missing inert call head `{name}`"),
            )
        })
    }
    let mut inputs = Vec::with_capacity(arguments.len());
    for argument in arguments {
        inputs.push(input(ctx, argument)?);
    }
    let call = diagnostic_call(ctx, name, inputs)?;
    ctx.construct(lookup(ctx, resource.reason())?, &[call])
}

/// A held identifier distinguishes the operation without registering a new
/// expression head for every declaration. It is never dispatched.
fn diagnostic_call(ctx: &Ctx<'_>, name: &str, inputs: Vec<Expr>) -> Result<Expr, Error> {
    let name = format!("uncomputed_{}", name.replace('_', "__").replace('.', "_"));
    let name = match ctx.existing_symbol(&name, &Decorations::default()) {
        Some(symbol) => symbol,
        None => ctx.symbol(&name, SymbolOptions::default())?,
    };
    let head = ctx
        .registry()
        .function(UNCOMPUTED)
        .ok_or_else(|| Error::new(ErrorKind::Internal, "missing inert call head `uncomputed`"))?;
    let mut args = Vec::with_capacity(inputs.len() + 1);
    args.push(name);
    args.extend(inputs);
    ctx.construct(head, &args)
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
        return diagnostic_call(ctx, ctx.registry().operation_name(id), Vec::new());
    }
    if *remaining == 0 {
        return diagnostic_call(ctx, "expression", Vec::new());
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
        .collect::<Result<_, _>>()?;
    diagnostic_call(ctx, name, children)
}

fn input(ctx: &Ctx<'_>, value: &Value) -> Result<Expr, Error> {
    let number = |value: i64| ctx.integer(Integer::from_i64(value));
    let tuple = |items: &[Expr]| ctx.construct(BuiltinFunction::Tuple.id(), items);
    match value {
        Value::Expr(expression) => input_expression(ctx, *expression),
        Value::Integer(value) => ctx.integer(value.clone()),
        Value::Text(text) => {
            // There is no text leaf. Preserve the UTF-8 bytes in one exact
            // integer, with a high sentinel to preserve trailing zero bytes.
            let bytes: Vec<_> = text.bytes().chain([1]).collect();
            let limbs = bytes
                .chunks(8)
                .map(|chunk| {
                    let mut limb = [0; 8];
                    limb[..chunk.len()].copy_from_slice(chunk);
                    u64::from_le_bytes(limb)
                })
                .collect();
            ctx.integer(Integer::from_sign_and_limbs(false, limbs))
        }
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
            }],
        },
        hint,
    ))
}
