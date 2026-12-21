//! Making expressions from nothing (symbols, integers, rationals, function
//! calls), reading integers back, and the arithmetic every binding offers
//! as operators. Expression handles are plain 64-bit values: equal
//! handles are equal expressions (nodes are interned), and nothing is
//! freed one by one.

use std::ffi::c_char;

use verin::{Ctx, Error, ErrorKind, Expr, FactBits, Integer, Rational, SymbolOptions};

use crate::calls;
use crate::context::Context;
use crate::raw::{self, invalid};
use crate::status::Status;
use crate::values::{integer_of, optional_expression};

/// Options for `verin_symbol`. Start from `verin_symbol_options_init`.
#[repr(C)]
#[allow(non_camel_case_types)]
pub struct verin_symbol_options {
    /// `sizeof(verin_symbol_options)`, set by the init function.
    pub size: usize,
    /// The set the symbol belongs to; 0 (`VERIN_NO_EXPRESSION`) for
    /// `Complexes`.
    pub domain: u64,
}

/// Fills `options` with the defaults.
///
/// # Safety
///
/// `options` is null or valid for one write of `verin_symbol_options`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_symbol_options_init(options: *mut verin_symbol_options) {
    let defaults = verin_symbol_options {
        size: size_of::<verin_symbol_options>(),
        domain: 0,
    };
    // SAFETY: null or writable, per the contract.
    unsafe { raw::clear(options, defaults) }
}

/// The symbol with this name in the context's workspace (one name, one
/// symbol; redefining it with another domain is a `NameConflict`).
///
/// # Safety
///
/// `ctx` is null or live; `name` is valid for `name_length` bytes (or
/// NUL-terminated for `VERIN_NUL_TERMINATED`); `options` is null or an
/// initialized `verin_symbol_options`; `result` is null or writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_symbol(
    ctx: *const Context,
    name: *const c_char,
    name_length: usize,
    options: *const verin_symbol_options,
    result: *mut u64,
) -> Status {
    // SAFETY: every pointer is null or valid for its use, per the contract.
    unsafe {
        calls::expression(ctx, result, |ctx| {
            let name = raw::text(name, name_length, "name")?;
            let size = raw::options_size(options);
            let domain = raw::field::<_, u64>(
                options,
                size,
                std::mem::offset_of!(verin_symbol_options, domain),
            )
            .and_then(optional_expression);
            ctx.symbol(
                name,
                SymbolOptions {
                    domain,
                    ..SymbolOptions::default()
                },
            )
        })
    }
}

/// The integer `value`.
///
/// # Safety
///
/// `ctx` is null or live; `result` is null or writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_integer(
    ctx: *const Context,
    value: i64,
    result: *mut u64,
) -> Status {
    // SAFETY: the pointers are null or valid, per the contract.
    unsafe { calls::expression(ctx, result, |ctx| ctx.integer(Integer::from_i64(value))) }
}

/// The integer written in decimal (an optional sign, then digits), of any
/// size.
///
/// # Safety
///
/// As for `verin_symbol`, with `text` for `name`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_integer_from_text(
    ctx: *const Context,
    text: *const c_char,
    text_length: usize,
    result: *mut u64,
) -> Status {
    // SAFETY: every pointer is null or valid for its use, per the contract.
    unsafe {
        calls::expression(ctx, result, |ctx| {
            let text = raw::text(text, text_length, "text")?;
            let value = Integer::parse_decimal(text, ctx.run()).map_err(|_| {
                invalid(
                    "text",
                    format!(
                        "'{text}' is not an integer: write an optional sign, then decimal digits"
                    ),
                )
            })?;
            ctx.integer(value)
        })
    }
}

/// The rational `numerator / denominator` in lowest terms (an integer when
/// it is one). A zero denominator is `Undefined`.
///
/// # Safety
///
/// `ctx` is null or live; `result` is null or writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_rational(
    ctx: *const Context,
    numerator: i64,
    denominator: i64,
    result: *mut u64,
) -> Status {
    // SAFETY: the pointers are null or valid, per the contract.
    unsafe {
        calls::expression(ctx, result, |ctx| {
            let numerator = Integer::from_i64(numerator);
            let denominator = Integer::from_i64(denominator);
            if denominator.is_zero() {
                return divide(ctx, ctx.integer(numerator)?, ctx.integer(denominator)?);
            }
            ctx.rational(Rational::new(numerator, denominator, ctx.run())?)
        })
    }
}

/// The value of an integer expression, if it fits in 64 bits (otherwise
/// `InvalidArgument`: read it as text with `verin_to_text`).
///
/// # Safety
///
/// `ctx` is null or live; `result` is null or writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_integer_to_int64(
    ctx: *const Context,
    expression: u64,
    result: *mut i64,
) -> Status {
    // SAFETY: the pointers are null or valid, per the contract.
    unsafe {
        raw::clear(result, 0);
        calls::nothing(ctx, |ctx| {
            let value = integer_of(ctx, Expr::from_bits(expression), "expression")?;
            let small = value.to_i64().ok_or_else(|| {
                invalid(
                    "expression",
                    format!("{value} does not fit in 64 bits; read it with verin_to_text"),
                )
            })?;
            raw::write(result, small, "result")
        })
    }
}

fn minus_one(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    ctx.integer(Integer::from_i64(-1))
}

/// `a / b`: `a * b^-1`, as every binding's division.
fn divide(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    ctx.multiply(a, ctx.power(b, minus_one(ctx)?)?)
}

/// Observe operands only if their facts allow an observation to change them.
/// Matrix dispatch precedes observation so pending inverses can become solves.
fn operator_operands(
    ctx: &Ctx<'_>,
    operation: verin::Arithmetic,
    a: Expr,
    b: Expr,
) -> Result<(Expr, Option<Expr>), Error> {
    let left = ctx.facts(a)?;
    let right;
    if left.domain.shape.is_some() || {
        right = ctx.facts(b)?;
        right.domain.shape.is_some()
    } {
        let value = verin::matrix_binary(ctx, operation, a, b)?.expect("matrix shape was found");
        return Ok((value, None));
    }
    let observe = |e, bits: FactBits| {
        if bits.0 & (FactBits::HAS_PENDING | FactBits::PRESENTATION) != 0 {
            ctx.force(e)
        } else {
            Ok(e)
        }
    };
    Ok((observe(a, left.bits)?, Some(observe(b, right.bits)?)))
}

/// One arithmetic export: two expressions in, one out.
macro_rules! binary {
    ($(#[$documentation:meta])* $name:ident, $operation:ident, |$ctx:ident, $a:ident, $b:ident| $body:expr) => {
        $(#[$documentation])*
        ///
        /// # Safety
        ///
        /// `ctx` is null or live; `result` is null or writable.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(ctx: *const Context, a: u64, b: u64, result: *mut u64) -> Status {
            // SAFETY: the pointers are null or valid, per the contract.
            unsafe {
                calls::expression(ctx, result, |$ctx| {
                    let ($a, $b) = (Expr::from_bits(a), Expr::from_bits(b));
                    let (a, b) = operator_operands($ctx, verin::Arithmetic::$operation, $a, $b)?;
                    let ($a, $b) = match (a, b) {
                        (a, Some(b)) => (a, b),
                        (value, None) => return Ok(value),
                    };
                    if let Some(value) = verin::rounded_binary($ctx, verin::Arithmetic::$operation, $a, $b)? {
                        return Ok(value);
                    }
                    $body
                })
            }
        }
    };
}

binary!(
    /// `a + b`.
    verin_add,
    Add,
    |ctx, a, b| ctx.add(a, b)
);
binary!(
    /// `a - b`: `a + (-1) * b`.
    verin_subtract,
    Subtract,
    |ctx, a, b| ctx.add(a, ctx.multiply(minus_one(ctx)?, b)?)
);
binary!(
    /// `a * b`.
    verin_multiply,
    Multiply,
    |ctx, a, b| ctx.multiply(a, b)
);
binary!(
    /// `a / b`: `a * b^-1`; exact division by zero is `Undefined`.
    verin_divide,
    Divide,
    |ctx, a, b| divide(ctx, a, b)
);
binary!(
    /// `a ^ b`.
    verin_power,
    Power,
    |ctx, a, b| ctx.power(a, b)
);

/// `-a`: `(-1) * a`.
///
/// # Safety
///
/// `ctx` is null or live; `result` is null or writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_negate(ctx: *const Context, a: u64, result: *mut u64) -> Status {
    // SAFETY: the pointers are null or valid, per the contract.
    unsafe {
        calls::expression(ctx, result, |ctx| {
            let e = Expr::from_bits(a);
            let minus = minus_one(ctx)?;
            if let Some(value) = verin::matrix_binary(ctx, verin::Arithmetic::Multiply, minus, e)? {
                return Ok(value);
            }
            ctx.multiply(minus, ctx.force(e)?)
        })
    }
}

/// The function `name` (`"sin"`, `"Interval"`, ...) applied to
/// `arguments`, through construction: `sin(0)` is `0`.
///
/// # Safety
///
/// `ctx` is null or live; `name` as in `verin_symbol`; `arguments` is null
/// or valid for `count` handles; `result` is null or writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_construct(
    ctx: *const Context,
    name: *const c_char,
    name_length: usize,
    arguments: *const u64,
    count: usize,
    result: *mut u64,
) -> Status {
    // SAFETY: every pointer is null or valid for its use, per the contract.
    unsafe {
        calls::expression(ctx, result, |ctx| {
            let name = raw::text(name, name_length, "name")?;
            let arguments = raw::slice(arguments, count, "arguments")?;
            let function = ctx.registry().function(name).ok_or_else(|| {
                let suggestions = verin_hints::elementary_name(name)
                    .filter(|preferred| {
                        ctx.registry()
                            .function(verin_hints::elementary_lookup_name(preferred))
                            .is_some()
                    })
                    .map_or_else(Vec::new, |preferred| vec![preferred.to_owned()]);
                let mut message = format!("there is no function named '{name}'");
                match suggestions.as_slice() {
                    [] => {}
                    [only] => message.push_str(&format!("; did you mean '{only}'?")),
                    several => {
                        message.push_str(&format!("; did you mean one of: {}?", several.join(", ")))
                    }
                }
                Error::new(
                    ErrorKind::UnknownName {
                        name: name.to_owned(),
                        suggestions,
                    },
                    message,
                )
            })?;
            let mut short = [Expr::from_bits(0); 4];
            if let Some(slice) = short.get_mut(..arguments.len()) {
                for (slot, &bits) in slice.iter_mut().zip(arguments) {
                    *slot = Expr::from_bits(bits);
                }
                ctx.construct(function, slice)
            } else {
                let arguments: Vec<_> = arguments.iter().copied().map(Expr::from_bits).collect();
                ctx.construct(function, &arguments)
            }
        })
    }
}
