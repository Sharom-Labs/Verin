//! Construction over finite complex scalars. See docs/design/core-function-rules.md.
mod add;
mod buffer;
mod exact;
mod factorial;
mod facts;
mod full_exact;
mod guards;
#[doc(hidden)]
pub use guards::generator_guards;
pub mod infinite;
mod kronecker;
mod multiply;
mod piecewise;
mod power;
mod rounded;

#[doc(hidden)]
#[doc(hidden)]
pub use rounded::arithmetic as rounded_arithmetic;
pub use rounded::function as rounded_function;

// Shared sufficient test, not an existential or universal quantifier.
#[doc(hidden)]
pub use full_exact::evaluate_exact_call;
#[doc(hidden)]
pub use piecewise::decide;
#[doc(hidden)]
pub use piecewise::register_piecewise_distribution;

use verin_kernel::{
    BuiltinFunction, Commutativity, Decorations, Error, Expr, FunctionDescriptor,
    FunctionProperties, Identity, PropertyValue, RegistrationError, RegistryBuilder, RuleOutcome,
};

/// The per-function property (`PropertyValue::Flag(true)`) of a total
/// function: a call is a finite complex value wherever its arguments are
/// defined, as `f : ℂ → ℂ` in Lean (`exp`, `sin`, `pi`; not `log` or
/// `tan`). The crate that owns the function sets it; the erasure check
/// `D(t)` reads it, so dropping `exp(x)` from `0·exp(x)` or `exp(x)⁰`
/// needs nothing beyond `x`'s own definedness.
pub const TOTAL: &str = "total";

/// The property of a container (a tuple, a set, a vector): defined, though
/// not a number, wherever its arguments are.
pub const DEFINED_WITH_ARGUMENTS: &str = "defined_with_arguments";

/// The property (`PropertyValue::Native`) of a unary function defined
/// exactly where some expression in its argument is not zero: given `z`, the
/// hook returns that expression (`1 + z²` for the principal arctan).
pub const DEFINED_WHERE_NONZERO: &str = "defined_where_nonzero";

/// The property of a unary function that is zero at zero (`abs`,
/// `conjugate`): a nonzero value has a nonzero argument.
pub const ZERO_AT_ZERO: &str = "zero_at_zero";

/// The analogous property for unary functions defined on every finite real
/// input, but not on all complex inputs (for example the principal arctan).
/// Erasing a call still requires the argument itself to be defined.
pub const TOTAL_ON_REALS: &str = "total_on_reals";

/// The per-function property (`PropertyValue::Flag(true)`) of the constant
/// `E`: a power with it as base constructs `exp` of the exponent, for every
/// exponent (`E^u = exp(u·log E) = exp(u)`, `Verin.Rules.eulerPower`), so
/// `E^u` and `exp(u)` are one node. The crate that owns `E` sets it.
pub const EXPONENTIAL_BASE: &str = "exponential_base";

/// Install the scalar arithmetic rules and the unevaluated condition vocabulary.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    use BuiltinFunction::*;
    for (function, name, arity) in [
        (Add, "add", None),
        (Multiply, "multiply", None),
        (Power, "power", Some(2)),
        (Equal, "equal", Some(2)),
        (NotEqual, "not_equal", Some(2)),
        (Less, "less", Some(2)),
        (LessOrEqual, "less_or_equal", Some(2)),
        (Greater, "greater", Some(2)),
        (GreaterOrEqual, "greater_or_equal", Some(2)),
        (Element, "element", Some(2)),
        (And, "and", None),
        (Or, "or", None),
        (Not, "not", Some(1)),
        (Implies, "implies", Some(2)),
        (ForAll, "for_all", None),
        (Exists, "exists", None),
        (True, "true", Some(0)),
        (False, "false", Some(0)),
        (Tuple, "tuple", None),
        (Hold, "hold", Some(1)),
        (Infinity, "infinity", Some(0)),
        (NegativeInfinity, "negative_infinity", Some(0)),
        (ComplexInfinity, "complex_infinity", Some(0)),
    ] {
        let mut descriptor = FunctionDescriptor {
            name: name.into(),
            arity,
            decorations: Decorations::default(),
            properties: FunctionProperties::default(),
            construct: None,
            facts: None,
        };
        match function {
            Add | Multiply => {
                descriptor.properties = FunctionProperties {
                    associative: true,
                    commutativity: Commutativity::AmongScalars,
                    identity: Some(Identity::Integer(if function == Add { 0 } else { 1 })),
                    keeps_definedness: true,
                    ..FunctionProperties::default()
                };
                descriptor.construct = Some(if function == Add {
                    add::construct
                } else {
                    multiply::construct
                });
                descriptor.facts = Some(facts::compute);
            }
            And | Or => descriptor.properties.associative = true,
            Power => {
                descriptor.properties.keeps_definedness = true;
                descriptor.construct = Some(power::construct);
                descriptor.facts = Some(facts::compute);
            }
            Hold | Tuple | ForAll | Exists => descriptor.properties.holds_arguments = true,
            Infinity | NegativeInfinity | ComplexInfinity => {
                descriptor.facts = Some(infinite::facts);
            }
            _ => {}
        }
        builder.builtin_function(function, descriptor)?;
        if matches!(function, Add | Multiply | Power) {
            let key = builder.property_key("canonical_polynomial_arithmetic");
            builder.function_property(function.id(), key, PropertyValue::Flag(true))?;
        }
    }
    let container = builder.property_key(DEFINED_WITH_ARGUMENTS);
    builder.function_property(Tuple.id(), container, PropertyValue::Flag(true))?;
    builder.keep_definedness(guards::keep_definedness)?;
    factorial::register(builder)?;
    piecewise::register(builder)?;
    kronecker::register(builder)
}

/// Keys collected on the stack up to this many; more go to the heap.
const INLINE_KEYS: usize = 32;

/// Whether two keys are equal. Sorts `keys`.
fn has_duplicate(keys: &mut [u64]) -> bool {
    keys.sort_unstable();
    keys.windows(2).any(|pair| pair[0] == pair[1])
}

/// One step of a 64-bit FNV-1a over handle bits: equal sequences give equal
/// keys (unequal ones rarely collide, which only costs the full rule).
fn mix_key(key: u64, bits: u64) -> u64 {
    (key ^ bits).wrapping_mul(0x0000_0100_0000_01b3)
}

const KEY_START: u64 = 0xcbf2_9ce4_8422_2325;

fn finish(arguments: &[Expr], changed: bool) -> Result<RuleOutcome, Error> {
    match arguments {
        [only] => Ok(RuleOutcome::Replace(*only)),
        _ if changed => Ok(RuleOutcome::Rebuild(arguments.to_vec())),
        _ => Ok(RuleOutcome::Keep),
    }
}
