//! Unit atoms: `Unit(code)`, a positive real constant carrying its
//! dimension as a build-time fact. A quantity is an ordinary expression
//! with unit factors (`3·kg`), so every operation works on it unchanged.

use cedar_kernel::{
    Construction, Ctx, Decorations, DomainFact, Error, ErrorKind, Expr, FactBits, Facts,
    FunctionDescriptor, FunctionId, FunctionProperties, Integer, NodeView, PropertyValue,
    RegistrationError, RegistryBuilder, RuleOutcome, StandardDomain, Value,
};

use crate::catalogue::{Scale, Unit};
use crate::dimension::OFFSET_FLAG;

/// The head of unit atoms. Capitalized like the set heads, so a variable
/// called `unit` in parsed text stays a variable.
pub(crate) const NAME: &str = "Unit";

/// The property printing reads to print a unit atom by its symbol, and the
/// parser's bracket syntax resolves through the `unit` operation.
pub(crate) const UNIT_NAME_PROPERTY: &str = "unit_name";

/// Set by core functions' callers on total functions (see
/// `cedar_core_functions::TOTAL`): a unit is defined everywhere, so
/// `0·kg` is `0` with nothing to guard.
const TOTAL: &str = "total";

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<FunctionId, RegistrationError> {
    let id = builder.function(FunctionDescriptor {
        name: NAME.into(),
        decorations: Decorations::default(),
        arity: Some(1),
        properties: FunctionProperties::default(),
        construct: Some(construct),
        facts: Some(facts),
    })?;
    let name = builder.property_key(UNIT_NAME_PROPERTY);
    builder.function_property(id, name, PropertyValue::Native(unit_name))?;
    let total = builder.property_key(TOTAL);
    builder.function_property(id, total, PropertyValue::Flag(true))?;
    Ok(id)
}

/// The atom for `unit`.
pub(crate) fn atom(ctx: &Ctx<'_>, unit: Unit) -> Result<Expr, Error> {
    let function = ctx.registry().function(NAME).ok_or_else(not_registered)?;
    let code = ctx.integer(Integer::from_i64(unit.code()))?;
    ctx.construct(function, &[code])
}

pub(crate) fn not_registered() -> Error {
    Error::new(
        ErrorKind::Internal,
        "units are not registered in this registry; link and register cedar-units",
    )
}

/// The unit an expression is, if it is a unit atom.
pub(crate) fn unit_of(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Unit>, Error> {
    let NodeView::Call {
        function,
        arguments: [code],
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if !is_unit_function(ctx, function) {
        return Ok(None);
    }
    Ok(code_of(ctx, *code)?.and_then(Unit::from_code))
}

pub(crate) fn is_unit_function(ctx: &Ctx<'_>, function: FunctionId) -> bool {
    ctx.registry()
        .function_descriptor(function)
        .is_some_and(|descriptor| descriptor.name == NAME && descriptor.decorations.is_empty())
}

fn code_of(ctx: &Ctx<'_>, e: Expr) -> Result<Option<i64>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(value) => value.to_i64(),
        _ => None,
    })
}

fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let [code] = construction.arguments() else {
        return Err(invalid_code());
    };
    match code_of(ctx, *code)?.and_then(Unit::from_code) {
        Some(_) => Ok(RuleOutcome::Keep),
        None => Err(invalid_code()),
    }
}

fn invalid_code() -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "code".into(),
        },
        "Unit takes a catalogue code; get units by name with unit(\"kg\") or from cedar.units.si",
    )
}

/// A unit is a positive real constant; its dimension goes in the
/// `dimension` slot (an offset scale is flagged, so arithmetic on it raises).
fn facts(ctx: &Ctx<'_>, _: FunctionId, arguments: &[Expr]) -> Facts {
    let real = StandardDomain::REALS
        | StandardDomain::COMPLEXES
        | StandardDomain::EXTENDED_REALS
        | StandardDomain::EXTENDED_COMPLEXES;
    let mut facts = Facts {
        domain: DomainFact {
            standard: StandardDomain(real),
            shape: None,
            custom: None,
        },
        bits: FactBits(
            FactBits::POSITIVE | FactBits::NONZERO | FactBits::NONNEGATIVE | FactBits::SCALAR,
        ),
        slots: Vec::new(),
    };
    let unit = match arguments {
        [code] => code_of(ctx, *code).ok().flatten().and_then(Unit::from_code),
        _ => None,
    };
    if let (Some(unit), Some(slot)) = (unit, ctx.fact_slot(crate::checks::SLOT)) {
        // Catalogue dimensions are always in range.
        if let Some(mut value) = unit.entry.dimension.to_fact() {
            if matches!(unit.entry.scale, Scale::Offset { .. }) {
                value.0 |= OFFSET_FLAG;
            }
            facts.slots.push((slot, value));
        }
    }
    facts
}

/// The `unit_name` property: the printed symbol of a unit atom.
fn unit_name(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(e)] = arguments else {
        return Err(invalid_code());
    };
    match unit_of(ctx, *e)? {
        Some(unit) => Ok(Value::Text(unit.name())),
        None => Err(invalid_code()),
    }
}
