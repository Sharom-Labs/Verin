//! Build an inert, printable expression for an interrupted operation. It
//! describes the original invocation without evaluating any of its inputs.

use verin_kernel::{
    BuiltinFunction, Ctx, Decorations, Error, ErrorKind, Expr, FunctionDescriptor, FunctionId,
    FunctionProperties, Integer, OperationId, PropertyValue, RegistrationError, RegistryBuilder,
    Truth, Value,
};

const TIME: &str = "time_limit";
const MEMORY: &str = "memory_limit";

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
    let key = builder.property_key("unevaluated_operation");
    builder.operation(
        crate::call_budget::RESUME_BUDGETED,
        crate::call_budget::pending_body,
    )?;
    for resource in [Resource::Time, Resource::Memory] {
        let head = register_head(builder, resource.reason(), Some(1))?;
        builder.function_property(head, key, PropertyValue::Text(resource.reason().into()))?;
    }
    for name in crate::declared_operations() {
        register_head(builder, &call_head(name), None)?;
    }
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
            ..FunctionProperties::default()
        },
        construct: None,
        facts: None,
    })
}

fn call_head(name: &str) -> String {
    // Operation names can contain dots, which are not expression identifiers.
    format!("uncomputed_{}", name.replace('_', "__").replace('.', "_"))
}

pub(crate) fn interrupted_call(
    ctx: &Ctx<'_>,
    operation: OperationId,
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
    let name = ctx.registry().operation_name(operation);
    let head = lookup(ctx, &call_head(name))?;
    let arguments = arguments
        .iter()
        .map(|value| input(ctx, value))
        .collect::<Result<Vec<_>, _>>()?;
    let call = ctx.construct(head, &arguments)?;
    ctx.construct(lookup(ctx, resource.reason())?, &[call])
}

fn input(ctx: &Ctx<'_>, value: &Value) -> Result<Expr, Error> {
    let number = |value: i64| ctx.integer(Integer::from_i64(value));
    let tuple = |items: &[Expr]| ctx.construct(BuiltinFunction::Tuple.id(), items);
    match value {
        Value::Expr(expression) => Ok(*expression),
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
        Value::List(items) => tuple(
            &items
                .iter()
                .map(|item| input(ctx, item))
                .collect::<Result<Vec<_>, _>>()?,
        ),
        Value::Certificate(certificate) => tuple(&[certificate.claim]),
        // An opaque callback cannot be embedded in an expression. This
        // representation is diagnostic, never used as the cache/resume key.
        Value::Nothing | Value::CostFunction(_) => tuple(&[]),
    }
}
