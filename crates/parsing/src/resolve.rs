//! Names resolve in the workspace: a registered function or constant by
//! exact name, then an existing symbol, then a new symbol with the default
//! domain. An unknown function call raises with suggestions.

use verin_kernel::{Ctx, Decorations, Error, ErrorKind, Expr, SymbolOptions};

use crate::source::Source;

/// A bare name: a constant (`π`), a function as a value (`sin`), an
/// existing symbol, or a new one.
pub(crate) fn name(ctx: &Ctx<'_>, name: &str, decorations: &Decorations) -> Result<Expr, Error> {
    let registry = ctx.registry();
    if let Some(function) = registry.decorated_function(name, decorations) {
        let nullary = registry
            .function_descriptor(function)
            .is_some_and(|descriptor| descriptor.arity == Some(0));
        return if nullary {
            ctx.construct(function, &[])
        } else {
            ctx.function_value(function)
        };
    }
    if let Some(symbol) = ctx.existing_symbol(name, decorations) {
        return Ok(symbol);
    }
    ctx.symbol(
        name,
        SymbolOptions {
            decorations: decorations.clone(),
            domain: None,
        },
    )
}

/// A character such as `ℝ`, which stands for a registered value.
pub(crate) fn reserved(
    ctx: &Ctx<'_>,
    source: &Source,
    character: char,
    name: &str,
    (start, end): (usize, usize),
) -> Result<Expr, Error> {
    match ctx.registry().function(name) {
        Some(_) => self::name(ctx, name, &Decorations::default()),
        None => Err(Error::new(
            ErrorKind::UnknownName {
                name: name.to_string(),
                suggestions: Vec::new(),
            },
            source.message(
                start,
                end,
                &format!("'{character}' means {name}, which is not available: the area that defines it is not loaded"),
            ),
        )),
    }
}

/// `name(arguments)`: a registered function, or a symbol applied as a head.
pub(crate) fn call(
    ctx: &Ctx<'_>,
    source: &Source,
    name: &str,
    decorations: &Decorations,
    arguments: &[Expr],
    (start, end): (usize, usize),
) -> Result<Expr, Error> {
    if let Some(function) = ctx.registry().decorated_function(name, decorations) {
        return ctx.construct(function, arguments);
    }
    if let Some(symbol) = ctx.existing_symbol(name, decorations) {
        return ctx.apply(symbol, arguments);
    }
    if let Some(head) = primed(ctx, name, decorations, arguments.len())? {
        return ctx.apply(head, arguments);
    }
    let suggestions = verin_hints::elementary_name(name)
        .filter(|preferred| {
            ctx.registry()
                .function(verin_hints::elementary_lookup_name(preferred))
                .is_some()
        })
        .map_or_else(
            || ctx.registry().suggest_function(name),
            |preferred| vec![preferred.to_owned()],
        );
    let hint = match suggestions.as_slice() {
        [] => String::new(),
        [only] => format!("; did you mean '{only}'?"),
        several => format!(
            "; did you mean one of: {}?",
            several
                .iter()
                .map(|s| format!("'{s}'"))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    };
    Err(Error::new(
        ErrorKind::UnknownName {
            name: name.to_string(),
            suggestions,
        },
        source.message(
            start,
            end,
            &format!("there is no function named '{name}'{hint}"),
        ),
    ))
}

/// `f′` called with one argument, where no symbol is named `f′` but `f`
/// exists: the derivative of `f`, `derivative_of(f, 1)`. With several
/// primes, the longest existing name wins (`f′″` is `f′` differentiated
/// twice when a symbol `f′` exists).
fn primed(
    ctx: &Ctx<'_>,
    name: &str,
    decorations: &Decorations,
    arguments: usize,
) -> Result<Option<Expr>, Error> {
    if decorations.primes == 0 || arguments != 1 {
        return Ok(None);
    }
    let mut base = decorations.clone();
    for count in 1..=decorations.primes {
        base.primes = decorations.primes - count;
        if let Some(function) = ctx.existing_symbol(name, &base) {
            let mut head = function;
            for _ in 0..count {
                head = derivative(ctx, head, 1)?;
            }
            return Ok(Some(head));
        }
    }
    Ok(None)
}

/// `derivative_of(function, position)`, the head `∂ᵢf`, registered by the
/// calculus area.
pub(crate) fn derivative(ctx: &Ctx<'_>, function: Expr, position: u64) -> Result<Expr, Error> {
    let Some(derivative_of) = ctx.registry().function("derivative_of") else {
        return Err(Error::new(
            ErrorKind::UnknownName {
                name: "derivative_of".into(),
                suggestions: Vec::new(),
            },
            "derivatives of functions need the calculus area, which is not loaded",
        ));
    };
    let position = ctx.integer(verin_kernel::Integer::from_i64(position as i64))?;
    ctx.construct(derivative_of, &[function, position])
}

/// A unit name inside brackets, looked up among units only (through the
/// `unit` operation a units plug-in registers), so `[m]` is the metre even
/// when a symbol `m` exists.
pub(crate) fn unit(
    ctx: &Ctx<'_>,
    source: &Source,
    name: &str,
    token: &crate::token::Token,
) -> Result<Expr, Error> {
    if ctx.operation("unit").is_none() {
        return Err(source.error(
            token.start,
            token.end,
            "units in brackets need the units plug-in, which this registry does not have",
        ));
    }
    match ctx.call_named("unit", &[verin_kernel::Value::Text(name.to_string())]) {
        Ok(verin_kernel::Value::Expr(e)) => Ok(e),
        Ok(_) => Err(source.error(
            token.start,
            token.end,
            "the unit lookup returned no expression",
        )),
        Err(error) => Err(source.error(token.start, token.end, &error.message)),
    }
}
