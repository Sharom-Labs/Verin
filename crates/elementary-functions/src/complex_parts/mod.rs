//! The complex-component functions: `abs` (the magnitude, the kernel's
//! built-in `Magnitude`), `conjugate`, `real_part`, `imaginary_part`,
//! `sign`, and `phase` (the principal argument), with their construction
//! rules, facts, enclosures, and operations. See
//! docs/design/complex-part-rules.md.
//!
//! All but `phase` are total. `sign(z)` is `z/|z|` and `sign(0) = 0`;
//! `phase(z)` is Mathlib's `Complex.arg` (in `(-π, π]`), undefined at zero
//! (Mathlib's `arg 0 = 0` is a junk value).

mod conjugate;
mod definedness;
mod enclosure;
mod facts;
pub(super) mod gaussian;
mod magnitude;
mod negation;
mod operations;
mod parts;
mod phase;
mod sign;

use verin_kernel::{
    BuiltinFunction, ConstructRule, Ctx, Error, ErrorKind, Expr, FactsRule, FunctionId,
    Implementation, PropertyKey, PropertyValue, RegistrationError, RegistryBuilder,
};

/// One of the complex-component functions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Component {
    Magnitude,
    Conjugate,
    RealPart,
    ImaginaryPart,
    Sign,
    Phase,
}

impl Component {
    /// The registered function name (`abs` is the built-in `Magnitude`).
    pub(crate) fn name(self) -> &'static str {
        match self {
            Component::Magnitude => "abs",
            Component::Conjugate => "conjugate",
            Component::RealPart => "real_part",
            Component::ImaginaryPart => "imaginary_part",
            Component::Sign => "sign",
            Component::Phase => "phase",
        }
    }

    const NAMED: [Component; 5] = [
        Component::Conjugate,
        Component::RealPart,
        Component::ImaginaryPart,
        Component::Sign,
        Component::Phase,
    ];

    fn rules(self) -> (ConstructRule, Implementation) {
        match self {
            Component::Magnitude => (magnitude::construct, enclosure::magnitude),
            Component::Conjugate => (conjugate::construct, enclosure::conjugate),
            Component::RealPart => (parts::construct_real, enclosure::real_part),
            Component::ImaginaryPart => (parts::construct_imaginary, enclosure::imaginary_part),
            Component::Sign => (sign::construct, enclosure::sign),
            Component::Phase => (phase::construct, enclosure::phase),
        }
    }
}

/// Which complex-component function `function` is: the built-in
/// `Magnitude`, or an undecorated registered function of one of the other
/// names (named functions have identity by name). No allocation.
pub(crate) fn part_of(ctx: &Ctx<'_>, function: FunctionId) -> Option<Component> {
    if function == BuiltinFunction::Magnitude.id() {
        return Some(Component::Magnitude);
    }
    let descriptor = ctx.registry().function_descriptor(function)?;
    if !descriptor.decorations.is_empty() {
        return None;
    }
    Component::NAMED
        .into_iter()
        .find(|part| part.name() == descriptor.name.as_str())
}

/// `part(argument)`, constructed.
pub(crate) fn build(ctx: &Ctx<'_>, part: Component, argument: Expr) -> Result<Expr, Error> {
    if part == Component::Magnitude {
        return ctx.construct_builtin(BuiltinFunction::Magnitude, &[argument]);
    }
    let function = ctx.registry().function(part.name()).ok_or_else(|| {
        Error::new(
            ErrorKind::Internal,
            format!(
                "internal error: the function '{}' is not registered; please report this bug",
                part.name()
            ),
        )
    })?;
    ctx.construct(function, &[argument])
}

/// Registers the functions with their rules, facts, and enclosures, and
/// the operations that build them.
pub(crate) fn register(
    builder: &mut RegistryBuilder,
    key: PropertyKey,
    total: PropertyKey,
) -> Result<(), RegistrationError> {
    let facts = Some(facts::compute as FactsRule);
    let zero_at_zero = builder.property_key(verin_core_functions::ZERO_AT_ZERO);
    let (construct, hook) = Component::Magnitude.rules();
    let id = builder.builtin_function(
        BuiltinFunction::Magnitude,
        crate::descriptor(Component::Magnitude.name(), 1, Some(construct), facts),
    )?;
    builder.function_property(id, key, PropertyValue::Native(hook))?;
    builder.function_property(id, total, PropertyValue::Flag(true))?;
    builder.function_property(id, zero_at_zero, PropertyValue::Flag(true))?;
    for part in Component::NAMED {
        let (construct, hook) = part.rules();
        let id = builder.function(crate::descriptor(part.name(), 1, Some(construct), facts))?;
        builder.function_property(id, key, PropertyValue::Native(hook))?;
        if part != Component::Phase {
            builder.function_property(id, total, PropertyValue::Flag(true))?;
            builder.function_property(id, zero_at_zero, PropertyValue::Flag(true))?;
        }
    }
    operations::register(builder)
}
