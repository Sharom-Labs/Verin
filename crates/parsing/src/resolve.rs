//! Names resolve in the workspace: a registered function or constant by
//! exact name, then an existing symbol, then a new symbol with the default
//! domain. An unknown function call raises with suggestions.

use cedar_kernel::{Ctx, Decorations, Error, ErrorKind, Expr, SymbolOptions};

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
    let suggestions = ctx.registry().suggest_function(name);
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
