//! The `dimension` fact slot: every node that contains a unit (or a
//! `quantity=` symbol) gets its dimension when it is built, and a node whose
//! dimensions don't fit raises at construction (`kg + m` is an error, never
//! a warning).
//!
//! Unit-free work pays one check per argument (an empty slot list) and
//! nothing else: the slot is absent on every node without units.
//!
//! The rules, by function:
//!
//! - sums, piecewise values, and relations: every term or side has one
//!   dimension (a term without units is dimensionless; the integer 0 fits
//!   any dimension in a relation, as in `m > 0`);
//! - products: dimensions multiply;
//! - powers: a base with a dimension takes only a rational number as
//!   exponent; exponents are dimensionless;
//! - `abs`, `conjugate`, `real_part`, `imaginary_part`, and `hold` keep
//!   their argument's dimension;
//! - logic, membership, and tuples carry no dimension;
//! - every other function (`exp`, `sin`, `log`, ...) takes dimensionless
//!   arguments.
//!
//! An application of an undefined function (`f(t)`) may take quantities;
//! its value has no known dimension yet, so it counts as dimensionless.

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, FactSlotDescriptor, FactSlotId, FactValue,
    FunctionId, NodeView, RegistrationError, RegistryBuilder,
};

use crate::dimension::{Dimension, OFFSET_FLAG};

/// The slot's exact name.
pub const SLOT: &str = "dimension";

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<FactSlotId, RegistrationError> {
    builder.fact_slot(FactSlotDescriptor {
        name: SLOT.into(),
        hook,
    })
}

/// The dimension of `e`: `None` when it contains no units at all.
pub fn dimension_of(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Dimension>, Error> {
    let Some(slot) = ctx.fact_slot(SLOT) else {
        return Ok(None);
    };
    Ok(slot_value(ctx, slot, e)?.map(Dimension::from_fact))
}

fn slot_value(ctx: &Ctx<'_>, slot: FactSlotId, e: Expr) -> Result<Option<FactValue>, Error> {
    let facts = ctx.facts(e)?;
    Ok(facts
        .slots
        .iter()
        .find(|(id, _)| *id == slot)
        .map(|(_, value)| *value))
}

fn hook(ctx: &Ctx<'_>, view: NodeView<'_>) -> Result<Option<FactValue>, Error> {
    match view {
        NodeView::Call {
            function,
            arguments,
        } => {
            if !any_slot(ctx, arguments)? {
                return Ok(None);
            }
            call(ctx, function, arguments)
        }
        NodeView::Symbol(id) => match ctx.symbol_definition(id)?.domain {
            Some(domain) => symbol(ctx, domain),
            None => Ok(None),
        },
        NodeView::Apply { arguments, .. } => {
            if any_slot(ctx, arguments)? {
                reject_offsets(ctx, arguments)?;
            }
            Ok(None)
        }
        _ => Ok(None),
    }
}

/// Whether any argument carries a slot value: the whole cost of units for
/// unit-free construction.
#[inline]
fn any_slot(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<bool, Error> {
    for &argument in arguments {
        if !ctx.facts(argument)?.slots.is_empty() {
            return Ok(true);
        }
    }
    Ok(false)
}

fn symbol(ctx: &Ctx<'_>, domain: Expr) -> Result<Option<FactValue>, Error> {
    Ok(crate::quantities::kind_of_set(ctx, domain)?.and_then(|kind| kind.dimension.to_fact()))
}

/// The dimensions of the arguments (`None` for unit-free ones).
fn dimensions(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<Vec<Option<Dimension>>, Error> {
    let slot = ctx
        .fact_slot(SLOT)
        .ok_or_else(crate::atoms::not_registered)?;
    reject_offsets(ctx, arguments)?;
    arguments
        .iter()
        .map(|&argument| Ok(slot_value(ctx, slot, argument)?.map(Dimension::from_fact)))
        .collect()
}

/// `20·celsius` and every other arithmetic on an offset scale raises.
fn reject_offsets(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<(), Error> {
    let Some(slot) = ctx.fact_slot(SLOT) else {
        return Ok(());
    };
    for &argument in arguments {
        if slot_value(ctx, slot, argument)?.is_some_and(|value| value.0 & OFFSET_FLAG != 0) {
            return Err(Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "unit".into(),
                },
                "celsius is an offset scale, not a factor: write celsius.at(20) for the temperature 20 °C, or celsius.difference(5) for a change of 5 °C",
            ));
        }
    }
    Ok(())
}

fn fact(dimension: Dimension) -> Result<Option<FactValue>, Error> {
    match dimension.to_fact() {
        Some(value) => Ok(Some(value)),
        None => Err(unsupported(&dimension.to_string())),
    }
}

fn unsupported(dimension: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "exponent".into(),
        },
        format!(
            "the dimension {dimension} needs an exponent beyond ±21 or not a multiple of 1/12, which units do not support yet"
        ),
    )
}

fn call(
    ctx: &Ctx<'_>,
    function: FunctionId,
    arguments: &[Expr],
) -> Result<Option<FactValue>, Error> {
    use BuiltinFunction as B;
    if crate::offset::is_display(ctx, function) {
        return fact(Dimension::base(4));
    }
    if crate::tag::is_head(ctx, function) {
        return fact(dimension_of(ctx, arguments[0])?.unwrap_or_default());
    }
    use crate::conversion::Signature;
    let dimensions = dimensions(ctx, arguments)?;
    let is = |builtin: BuiltinFunction| function == builtin.id();
    if is(B::Add) {
        let dimension = same(ctx, arguments, &dimensions, false, "add")?;
        Signature::common(ctx, arguments.iter().copied(), false)?;
        return fact(dimension);
    }
    if is(B::Multiply) {
        let product = dimensions
            .iter()
            .flatten()
            .fold(Dimension::DIMENSIONLESS, |product, &d| product.multiply(d));
        Signature::product(ctx, arguments, product)?;
        return fact(product);
    }
    if is(B::Power) {
        let result = power(ctx, arguments, &dimensions)?;
        if let [base, exponent] = arguments {
            Signature::power(
                ctx,
                *base,
                *exponent,
                result.map(Dimension::from_fact).unwrap_or_default(),
            )?;
        }
        return Ok(result);
    }
    let relations = [
        B::Equal,
        B::NotEqual,
        B::Less,
        B::LessOrEqual,
        B::Greater,
        B::GreaterOrEqual,
    ];
    if relations.into_iter().any(is) {
        same(ctx, arguments, &dimensions, true, "compare")?;
        Signature::common(ctx, arguments.iter().copied(), true)?;
        return Ok(None);
    }
    let carries_none = [
        B::Element,
        B::And,
        B::Or,
        B::Not,
        B::Implies,
        B::ForAll,
        B::Exists,
        B::Tuple,
    ];
    let name = ctx
        .registry()
        .function_descriptor(function)
        .filter(|descriptor| descriptor.decorations.is_empty())
        .map(|descriptor| descriptor.name.as_str());
    if carries_none.into_iter().any(is)
        || matches!(
            name,
            Some("FiniteSet" | "Union" | "ImageSet" | "sign" | "phase")
        )
    {
        return Ok(None);
    }
    if keeps_dimension(ctx, function) {
        return fact(dimensions[0].unwrap_or_default());
    }
    if is(B::Piecewise) {
        // Values sit at even positions, conditions at odd ones.
        let values: Vec<Expr> = arguments.iter().step_by(2).copied().collect();
        let value_dimensions: Vec<Option<Dimension>> =
            dimensions.iter().step_by(2).copied().collect();
        let dimension = same(ctx, &values, &value_dimensions, false, "join")?;
        Signature::common(ctx, values, false)?;
        return fact(dimension);
    }
    if ctx.registry().function("integral") == Some(function)
        && let [integrand, variable] = dimensions.as_slice()
    {
        return fact(
            integrand
                .unwrap_or_default()
                .multiply(variable.unwrap_or_default()),
        );
    }
    // Everything else takes dimensionless arguments.
    for (position, dimension) in dimensions.iter().enumerate() {
        if let Some(dimension) = dimension
            && !dimension.is_dimensionless()
        {
            let name = ctx
                .registry()
                .function_descriptor(function)
                .map_or("this function", |descriptor| descriptor.name.as_str());
            return Err(mismatch(format!(
                "{name} takes a dimensionless argument, but argument {} has dimension {dimension}; divide by a reference quantity first",
                position + 1
            )));
        }
    }
    Ok(Some(FactValue(0)))
}

pub(crate) fn keeps_dimension(ctx: &Ctx<'_>, function: FunctionId) -> bool {
    matches!(function, id if id == BuiltinFunction::Hold.id() || id == BuiltinFunction::Magnitude.id())
        || ctx
            .registry()
            .function_descriptor(function)
            .is_some_and(|descriptor| {
                descriptor.decorations.is_empty()
                    && matches!(
                        descriptor.name.as_str(),
                        "conjugate" | "real_part" | "imaginary_part"
                    )
            })
}

/// The one dimension every argument has. With `zero_fits`, the integer 0
/// fits any dimension (`m > 0`).
fn same(
    ctx: &Ctx<'_>,
    arguments: &[Expr],
    dimensions: &[Option<Dimension>],
    zero_fits: bool,
    verb: &str,
) -> Result<Dimension, Error> {
    let mut common: Option<Dimension> = None;
    for (&argument, dimension) in arguments.iter().zip(dimensions) {
        if zero_fits && dimension.is_none() && is_zero(ctx, argument)? {
            continue;
        }
        let dimension = dimension.unwrap_or_default();
        match common {
            None => common = Some(dimension),
            Some(existing) if existing == dimension => {}
            Some(existing) => {
                return Err(mismatch(format!(
                    "cannot {verb} quantities of different dimensions: {existing} and {dimension}{}",
                    if dimension.is_dimensionless() || existing.is_dimensionless() {
                        " (a symbol without quantity= is a plain number)"
                    } else {
                        ""
                    }
                )));
            }
        }
    }
    Ok(common.unwrap_or_default())
}

pub(crate) fn is_zero(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(matches!(ctx.view(e)?, NodeView::Integer(value) if value.is_zero()))
}

fn power(
    ctx: &Ctx<'_>,
    arguments: &[Expr],
    dimensions: &[Option<Dimension>],
) -> Result<Option<FactValue>, Error> {
    let ([_, exponent], [base_dimension, exponent_dimension]) = (arguments, dimensions) else {
        return Ok(None);
    };
    if let Some(dimension) = exponent_dimension
        && !dimension.is_dimensionless()
    {
        return Err(mismatch(format!(
            "an exponent must be dimensionless, but this one has dimension {dimension}"
        )));
    }
    let Some(base_dimension) = base_dimension else {
        // A dimensionless exponent with units (`2^(m/km)`).
        return Ok(Some(FactValue(0)));
    };
    if base_dimension.is_dimensionless() {
        return Ok(Some(FactValue(0)));
    }
    let (numerator, denominator) = match ctx.view(*exponent)? {
        NodeView::Integer(value) => (value.to_i64(), Some(1)),
        NodeView::Rational(value) => (value.numerator().to_i64(), value.denominator().to_i64()),
        _ => (None, None),
    };
    match (numerator, denominator) {
        (Some(numerator), Some(denominator)) => {
            match base_dimension.power(numerator, denominator) {
                Some(dimension) => fact(dimension),
                None => Err(unsupported(&format!(
                    "({base_dimension}) to the power {numerator}/{denominator}"
                ))),
            }
        }
        _ => Err(mismatch(format!(
            "a quantity of dimension {base_dimension} can only be raised to a rational number, not a symbolic exponent"
        ))),
    }
}

pub(crate) fn mismatch(message: String) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "dimension".into(),
        },
        message,
    )
}
