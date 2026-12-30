//! The elementary functions `exp`, `log`, `sin`, `cos`, `tan`, and `sqrt`,
//! the inverse trigonometric functions `arcsin`, `arccos`, `arctan`, and
//! `arctan_xy`, the hyperbolic functions `sinh`, `cosh`, `tanh` and their
//! inverses `arsinh`, `arcosh`, `artanh`, the reciprocal spellings `sec`,
//! `csc`, `cot`, `sech`, `csch`, `coth` (which construct powers), the
//! constants `pi`, `E`, and `I`, their construction and facts rules, and
//! their guaranteed enclosures. See docs/design/elementary-function-rules.md.
//!
//! - `sqrt(t)` constructs `t^(1/2)` and `I` constructs `(-1)^(1/2)`, so the
//!   core power rules (and the exact checker) treat them like any power.
//! - `pi` and `E` are nullary functions: positive real constants. `E`
//!   has the property [`EXPONENTIAL_BASE`], so `E^u` constructs `exp(u)`.
//! - `abs`, `conjugate`, `real_part`, `imaginary_part`, `sign`, and `phase`
//!   (in `complex_parts`): the complex-component functions.
//! - `exp`, `log`, `sin`, `cos`, `tan`, the inverse trigonometric and
//!   hyperbolic functions, `pi`, `E`, and `I` have the
//!   per-function property [`ENCLOSURE`]: a guaranteed enclosure at a requested
//!   precision. The checking crate reaches it through the registry only.
//! - The functions defined everywhere (`exp`, `sin`, `cos`, `sinh`, `cosh`,
//!   `arcsin`, `arccos`, `arsinh`, `arcosh`, `pi`, `E`, and the complex
//!   components but `phase`) have the per-function property [`TOTAL`].

mod angles;
mod bessel;
mod beta_notation;
mod complex_parts;
mod compositions;
mod constants;
mod enclosure;
mod error_functions;
mod exponential;
mod facts;
mod gamma;
mod guards;
mod hyperbolic;
mod hypergeometric_notation;
mod infinite;
mod integrals;
mod inverse;
mod lambert;
mod logarithm;
mod named_facts;
mod names;
mod orthogonal_polynomials;
#[rustfmt::skip]
#[path = "generated/notation.rs"]
mod notation;
mod elliptic_notation;
mod lerch_notation;
mod parity;
mod polylog_notation;
mod reciprocal;
mod special_metadata;
mod zeta_notation;

mod roots;
mod special;
mod trigonometric;
mod uncommon;

use verin_kernel::{
    BuiltinFunction, ConstructRule, Ctx, Decorations, Error, ErrorKind, FactsRule,
    FunctionDescriptor, FunctionProperties, Implementation, PropertyValue, RegistrationError,
    RegistryBuilder, Value,
};

/// The per-function property holding a guaranteed enclosure, a
/// [`PropertyValue::Native`] called with
///
/// - `Value::Integer(precision)`: working precision in bits (1 to 100,000);
/// - one `Value::List` per argument (none for a constant): a complex box of
///   eight `Value::Integer`s, the real part's midpoint mantissa and
///   exponent and radius mantissa and exponent, then the same for the
///   imaginary part (each part is `mantissa * 2^exponent`, radius
///   nonnegative).
///
/// It returns the box of the function's values in the same eight-integer
/// form: every value at every point of the argument boxes lies inside. Its
/// width is about the arguments' width (propagated) plus `2^-precision`
/// relative. It raises `Undefined` when the function is undefined at every
/// point (`log` of an exact zero) and `PrecisionNotReached` when the boxes
/// are too wide to decide (they touch a pole or cross the branch cut of
/// `log`), never a junk value.
pub const ENCLOSURE: &str = "enclosure";

// Optional unary convention for an exact dyadic point: the precision,
// then the real and optional imaginary mantissa/exponent pairs. The
// result is the usual box or, for a real point, an odd word `m` whose
// interval is [(m-1) * 2^-61, (m+1) * 2^-61].
const POINT_ENCLOSURE: &str = "point_enclosure";
const GROUPED_ENCLOSURE: &str = "grouped_enclosure";
const FIRST_PARTIAL_ENCLOSURE: &str = "first_partial_enclosure";

/// The per-function property `Flag(true)` of a total function: a call is
/// a finite complex value wherever its arguments are defined. The core
/// functions' erasure check reads it (core's `TOTAL`, the same name), so
/// `exp(x)·exp(x)^-1` is `1` and `0·sin(x)` is `0`; `log`, `tan`, and the
/// other functions with poles don't have it.
pub const TOTAL: &str = "total";

/// The per-function property `Flag(true)` of `E`: core's power rule reads
/// it (core's `EXPONENTIAL_BASE`, the same name), so `E^u` constructs
/// `exp(u)` for every `u` and the two spellings are one node.
pub const EXPONENTIAL_BASE: &str = "exponential_base";

pub use constants::is_imaginary_unit;

/// Exact real and imaginary coefficients of a canonical Gaussian rational.
#[doc(hidden)]
pub fn gaussian_parts(
    ctx: &verin_kernel::Ctx<'_>,
    value: verin_kernel::Expr,
) -> Result<Option<(verin_kernel::Rational, verin_kernel::Rational)>, verin_kernel::Error> {
    complex_parts::gaussian::read(ctx, value)
        .map(|parts| parts.map(|parts| (parts.real, parts.imaginary)))
}

/// Construct a number from exact rectangular coefficients.
#[doc(hidden)]
pub fn gaussian_number(
    ctx: &verin_kernel::Ctx<'_>,
    real: &verin_kernel::Rational,
    imaginary: &verin_kernel::Rational,
) -> Result<verin_kernel::Expr, verin_kernel::Error> {
    complex_parts::gaussian::build(ctx, real, imaginary)
}

pub use notation::OPERATIONS;

#[doc(hidden)]
pub const STATIC_NOTATIONS: &[verin_kernel::StaticNotations] = &[notation::SPECIAL];

fn construct_notation(
    ctx: &Ctx<'_>,
    name: &str,
    arity: usize,
    args: &[Value],
) -> Result<Value, Error> {
    let wrong_arguments = || {
        Error::new(
            ErrorKind::InvalidArgument {
                parameter: "expression".into(),
            },
            format!("{name} takes {arity} expression argument(s)"),
        )
    };
    if args.len() != arity {
        return Err(wrong_arguments());
    }
    let head = ctx.registry().function(name).ok_or_else(|| {
        Error::new(
            ErrorKind::Internal,
            format!("{name} has no registered function"),
        )
    })?;
    let expression = |value: &Value| match value {
        Value::Expr(e) => Ok(*e),
        Value::Nothing if name == "laguerre" => ctx.integer(verin_kernel::Integer::ZERO),
        Value::Bool(flag) if name == "associated_legendre" => ctx.construct_builtin(
            if *flag {
                BuiltinFunction::True
            } else {
                BuiltinFunction::False
            },
            &[],
        ),
        _ => Err(wrong_arguments()),
    };
    // Keep the common arities allocation-free.
    let result = match args {
        [] => ctx.construct(head, &[]),
        [value] => ctx.construct(head, &[expression(value)?]),
        [first, second] => ctx.construct(head, &[expression(first)?, expression(second)?]),
        _ => {
            let operands = args.iter().map(expression).collect::<Result<Vec<_>, _>>()?;
            ctx.construct(head, &operands)
        }
    }?;
    Ok(Value::Expr(result))
}

/// Registers the functions, constants, and their enclosures.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    let key = builder.property_key(ENCLOSURE);
    let point = builder.property_key(POINT_ENCLOSURE);
    builder.property_key(GROUPED_ENCLOSURE);
    builder.property_key(FIRST_PARTIAL_ENCLOSURE);
    let rational_power = builder.property_key("rational_power_enclosure");
    builder.function_property(
        BuiltinFunction::Power.id(),
        rational_power,
        PropertyValue::Native(enclosure::small_root::rational_power),
    )?;
    let total = builder.property_key(TOTAL);
    let constant = builder.property_key("constant_enclosure");
    type Entry = (
        BuiltinFunction,
        &'static str,
        ConstructRule,
        Option<FactsRule>,
        Option<Implementation>,
    );
    let builtins: [Entry; 6] = [
        (
            BuiltinFunction::Exp,
            "exp",
            exponential::construct,
            Some(facts::compute),
            Some(enclosure::exp),
        ),
        (
            BuiltinFunction::Log,
            "log",
            logarithm::construct,
            Some(facts::compute),
            Some(enclosure::log),
        ),
        (
            BuiltinFunction::Sin,
            "sin",
            trigonometric::construct,
            Some(facts::compute),
            Some(enclosure::sin),
        ),
        (
            BuiltinFunction::Cos,
            "cos",
            trigonometric::construct,
            Some(facts::compute),
            Some(enclosure::cos),
        ),
        (
            BuiltinFunction::Tan,
            "tan",
            trigonometric::construct,
            Some(facts::compute),
            Some(enclosure::tan),
        ),
        // Never interned: it constructs a power.
        (
            BuiltinFunction::Sqrt,
            "sqrt",
            roots::construct,
            None,
            Some(enclosure::sqrt),
        ),
    ];
    for (function, name, construct, facts, enclosure) in builtins {
        let id = builder.builtin_function(function, descriptor(name, 1, Some(construct), facts))?;
        if let Some(hook) = enclosure {
            builder.function_property(id, key, PropertyValue::Native(hook))?;
            let at_point = match function {
                BuiltinFunction::Exp => enclosure::exp_point,
                BuiltinFunction::Sqrt => enclosure::sqrt_point,
                _ => hook,
            };
            builder.function_property(id, point, PropertyValue::Native(at_point))?;
        }
        if matches!(
            function,
            BuiltinFunction::Exp | BuiltinFunction::Sin | BuiltinFunction::Cos
        ) {
            builder.function_property(id, total, PropertyValue::Flag(true))?;
        }
        if function == BuiltinFunction::Tan {
            let defined_where = builder.property_key(verin_core_functions::DEFINED_WHERE_NONZERO);
            let cosine: Implementation = |ctx, z| called(ctx, BuiltinFunction::Cos.id(), z);
            builder.function_property(id, defined_where, PropertyValue::Native(cosine))?;
        }
    }
    let facts = Some(constants::facts as FactsRule);
    let pi = builder.function(descriptor(constants::PI, 0, None, facts))?;
    builder.function_property(pi, key, PropertyValue::Native(enclosure::pi))?;
    builder.function_property(pi, constant, PropertyValue::Native(enclosure::pi_call))?;
    builder.function_property(pi, total, PropertyValue::Flag(true))?;
    let euler = builder.function(descriptor(constants::EULER, 0, None, facts))?;
    builder.function_property(euler, key, PropertyValue::Native(enclosure::euler))?;
    builder.function_property(
        euler,
        constant,
        PropertyValue::Native(enclosure::euler_call),
    )?;
    builder.function_property(euler, total, PropertyValue::Flag(true))?;
    let base = builder.property_key(EXPONENTIAL_BASE);
    builder.function_property(euler, base, PropertyValue::Flag(true))?;
    // Never interned: it constructs `(-1)^(1/2)`. Its enclosure (the exact
    // box `0 + 1i`) lets the checker confirm that construction.
    let unit = Some(constants::imaginary_unit as ConstructRule);
    let unit = builder.function(descriptor(constants::IMAGINARY_UNIT, 0, unit, None))?;
    builder.function_property(unit, key, PropertyValue::Native(enclosure::imaginary_unit))?;
    register_named(builder, key, point, total)?;
    for (name, construct) in reciprocal::RULES {
        builder.function(descriptor(name, 1, Some(construct), None))?;
    }
    uncommon::register(builder, total)?;
    gamma::register(builder)?;
    bessel::register(builder)?;
    lambert::register(builder)?;
    complex_parts::register(builder, key, total)?;
    notation::register(builder)
}

/// The inverse trigonometric and hyperbolic functions: named functions
/// (identity by name, like `pi`), each with its own construction and facts
/// rule and its enclosure.
fn register_named(
    builder: &mut RegistryBuilder,
    key: verin_kernel::PropertyKey,
    point: verin_kernel::PropertyKey,
    total: verin_kernel::PropertyKey,
) -> Result<(), RegistrationError> {
    use names::Named;
    let total_on_reals = builder.property_key(verin_core_functions::TOTAL_ON_REALS);
    let defined_where = builder.property_key(verin_core_functions::DEFINED_WHERE_NONZERO);
    type Entry = (Named, ConstructRule, FactsRule, Implementation);
    let entries: [Entry; 10] = [
        (
            Named::Arcsin,
            |c| inverse::construct(c, Named::Arcsin),
            |ctx, _, a| named_facts::compute(ctx, Named::Arcsin, a),
            enclosure::arcsin,
        ),
        (
            Named::Arccos,
            |c| inverse::construct(c, Named::Arccos),
            |ctx, _, a| named_facts::compute(ctx, Named::Arccos, a),
            enclosure::arccos,
        ),
        (
            Named::Arctan,
            |c| inverse::construct(c, Named::Arctan),
            |ctx, _, a| named_facts::compute(ctx, Named::Arctan, a),
            enclosure::arctan,
        ),
        (
            Named::ArctanXY,
            inverse::construct_arctan_xy,
            |ctx, _, a| named_facts::compute(ctx, Named::ArctanXY, a),
            enclosure::arctan_xy,
        ),
        (
            Named::Sinh,
            |c| hyperbolic::construct(c, Named::Sinh),
            |ctx, _, a| named_facts::compute(ctx, Named::Sinh, a),
            enclosure::sinh,
        ),
        (
            Named::Cosh,
            |c| hyperbolic::construct(c, Named::Cosh),
            |ctx, _, a| named_facts::compute(ctx, Named::Cosh, a),
            enclosure::cosh,
        ),
        (
            Named::Tanh,
            |c| hyperbolic::construct(c, Named::Tanh),
            |ctx, _, a| named_facts::compute(ctx, Named::Tanh, a),
            enclosure::tanh,
        ),
        (
            Named::Arsinh,
            |c| inverse::construct(c, Named::Arsinh),
            |ctx, _, a| named_facts::compute(ctx, Named::Arsinh, a),
            enclosure::arsinh,
        ),
        (
            Named::Arcosh,
            |c| inverse::construct(c, Named::Arcosh),
            |ctx, _, a| named_facts::compute(ctx, Named::Arcosh, a),
            enclosure::arcosh,
        ),
        (
            Named::Artanh,
            |c| inverse::construct(c, Named::Artanh),
            |ctx, _, a| named_facts::compute(ctx, Named::Artanh, a),
            enclosure::artanh,
        ),
    ];
    for (named, construct, facts, enclosure) in entries {
        let id = builder.function(descriptor(
            named.name(),
            named.arity(),
            Some(construct),
            Some(facts),
        ))?;
        builder.function_property(id, key, PropertyValue::Native(enclosure))?;
        if named.arity() == 1 {
            let at_point = match named {
                Named::Sinh => enclosure::sinh_point,
                Named::Cosh => enclosure::cosh_point,
                Named::Tanh => enclosure::tanh_point,
                _ => enclosure,
            };
            builder.function_property(id, point, PropertyValue::Native(at_point))?;
        }
        if named.is_total() {
            builder.function_property(id, total, PropertyValue::Flag(true))?;
        } else if matches!(named, Named::Arctan | Named::Tanh) {
            // Verin.Rules.arctanReal and tanhReal: both functions have
            // complex poles but are defined at every finite real argument.
            builder.function_property(id, total_on_reals, PropertyValue::Flag(true))?;
        }
        let nonzero: Option<Implementation> = match named {
            Named::Arctan => Some(|ctx, z| inverse::one_plus_square_of(ctx, z, 1)),
            Named::Artanh => Some(|ctx, z| inverse::one_plus_square_of(ctx, z, -1)),
            Named::Tanh => Some(|ctx, z| {
                let cosh = ctx.registry().function(Named::Cosh.name());
                cosh.map_or(Ok(Value::Nothing), |cosh| called(ctx, cosh, z))
            }),
            _ => None,
        };
        if let Some(hook) = nonzero {
            builder.function_property(id, defined_where, PropertyValue::Native(hook))?;
        }
    }
    Ok(())
}

/// `function(z)` for a one-argument hook.
fn called(
    ctx: &Ctx<'_>,
    function: verin_kernel::FunctionId,
    arguments: &[Value],
) -> Result<Value, Error> {
    let &[Value::Expr(z)] = arguments else {
        return Ok(Value::Nothing);
    };
    ctx.construct(function, &[z]).map(Value::Expr)
}

fn descriptor(
    name: &str,
    arity: u32,
    construct: Option<ConstructRule>,
    facts: Option<FactsRule>,
) -> FunctionDescriptor {
    FunctionDescriptor {
        name: name.into(),
        decorations: Decorations::default(),
        arity: Some(arity),
        properties: FunctionProperties::default(),
        construct,
        facts,
    }
}
