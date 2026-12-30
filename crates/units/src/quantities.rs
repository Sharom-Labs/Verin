//! Quantity kinds as sets: `Quantities(kind, values)` is the set of
//! quantities of that kind whose value in coherent SI units lies in
//! `values`. `Symbol("m", quantity=units.mass)` is a symbol with this set
//! as its domain, which is exactly Lean's reading of a symbol: a variable
//! plus a membership hypothesis (`m ∈ masses`).
//!
//! `Quantities(kind)` alone takes the kind's default values (non-negative
//! for mass, absolute temperature, amount, and luminous intensity; real
//! otherwise). The first argument may also be a `Quantities` set, whose
//! kind is taken, so a binding builds `quantity=` with `domain=` as
//! `Quantities(kind_set, domain)`.

use verin_kernel::{
    Construction, Ctx, Decorations, Error, ErrorKind, Expr, FunctionDescriptor, FunctionId,
    FunctionProperties, Integer, NodeView, PropertyValue, RegistrationError, RegistryBuilder,
    RuleOutcome,
};

use crate::kinds::{self, Kind};

pub(crate) const NAME: &str = "Quantities";

/// The property the sets crate reads for a set it does not own: a set
/// whose members' facts every member of this set also has.
const MEMBER_FACTS_FROM: &str = "member_facts_from";

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<FunctionId, RegistrationError> {
    let id = builder.function(FunctionDescriptor {
        name: NAME.into(),
        decorations: Decorations::default(),
        arity: None,
        properties: FunctionProperties::default(),
        construct: Some(construct),
        facts: None,
    })?;
    let key = builder.property_key(MEMBER_FACTS_FROM);
    builder.function_property(id, key, PropertyValue::Formula(member_facts_from))?;
    let container = builder.property_key("defined_with_arguments");
    builder.function_property(id, container, PropertyValue::Flag(true))?;
    Ok(id)
}

/// The set of all quantities of `kind`, with its default values; with
/// `difference`, the signed kind (`units.mass.difference`), whose values
/// are all reals.
pub(crate) fn kind_set(ctx: &Ctx<'_>, kind: &Kind, difference: bool) -> Result<Expr, Error> {
    let function = ctx
        .registry()
        .function(NAME)
        .ok_or_else(crate::atoms::not_registered)?;
    let code = ctx.integer(Integer::from_i64(kinds::code(kind)))?;
    if difference {
        return ctx.construct(function, &[code, standard_set(ctx, "Reals")?]);
    }
    ctx.construct(function, &[code])
}

/// A kind by name: `"mass"`, or `"mass.difference"` for its signed partner.
pub(crate) fn kind_set_named(ctx: &Ctx<'_>, name: &str) -> Result<Expr, Error> {
    if name == "temperature.difference" {
        return kind_set(ctx, kinds::lookup(name)?, false);
    }
    match name.strip_suffix(".difference") {
        Some(base) => kind_set(ctx, kinds::lookup(base)?, true),
        None => kind_set(ctx, kinds::lookup(name)?, false),
    }
}

/// The kind of a `Quantities` set, if `e` is one.
pub(crate) fn kind_of_set(ctx: &Ctx<'_>, e: Expr) -> Result<Option<&'static Kind>, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    let is_quantities = ctx
        .registry()
        .function_descriptor(function)
        .is_some_and(|descriptor| descriptor.name == NAME && descriptor.decorations.is_empty());
    match (is_quantities, arguments.first()) {
        (true, Some(&code)) => code_kind(ctx, code),
        _ => Ok(None),
    }
}

fn code_kind(ctx: &Ctx<'_>, e: Expr) -> Result<Option<&'static Kind>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(value) => value.to_i64().and_then(kinds::from_code),
        _ => None,
    })
}

fn standard_set(ctx: &Ctx<'_>, name: &str) -> Result<Expr, Error> {
    let function = ctx.registry().function(name).ok_or_else(|| {
        Error::new(
            ErrorKind::Internal,
            "quantity kinds need the standard sets; register verin-sets",
        )
    })?;
    ctx.construct(function, &[])
}

fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let arguments = construction.arguments();
    let (first, values) = match arguments {
        [first] => (*first, None),
        [first, values] => (*first, Some(*values)),
        _ => return Err(usage()),
    };
    // A kind set as the first argument gives its kind.
    if let Some(kind) = kind_of_set(ctx, first)?
        && !matches!(ctx.view(first)?, NodeView::Integer(_))
    {
        let code = ctx.integer(Integer::from_i64(kinds::code(kind)))?;
        return Ok(RuleOutcome::Rebuild(
            values.map_or(vec![code], |v| vec![code, v]),
        ));
    }
    let Some(kind) = code_kind(ctx, first)? else {
        return Err(usage());
    };
    match values {
        Some(_) => Ok(RuleOutcome::Keep),
        None => {
            let default = if kind.nonnegative {
                "NonnegativeReals"
            } else {
                "Reals"
            };
            Ok(RuleOutcome::Rebuild(vec![
                first,
                standard_set(ctx, default)?,
            ]))
        }
    }
}

fn usage() -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "kind".into(),
        },
        "Quantities takes a quantity kind and optionally the set of its values; use quantity=units.mass (or another kind) on a Symbol",
    )
}

/// Members of `Quantities(kind, values)` are `v·u` for `v` in `values` and
/// a positive coherent unit `u`: real and signed as `v` is, but integral
/// only by accident of the unit, so integer and rational value sets give
/// only real (and sign) facts.
fn member_facts_from(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<Expr, Error> {
    let [_, values] = arguments else {
        return Err(usage());
    };
    let name = match ctx.view(*values)? {
        NodeView::Call {
            function,
            arguments: [],
        } => ctx
            .registry()
            .function_descriptor(function)
            .map(|descriptor| descriptor.name.as_str()),
        _ => None,
    };
    match name {
        Some("Naturals") => standard_set(ctx, "NonnegativeReals"),
        Some("Integers" | "Rationals") => standard_set(ctx, "Reals"),
        _ => Ok(*values),
    }
}
