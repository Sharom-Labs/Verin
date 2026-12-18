//! Function spaces: `Functions(codomain, arity)`, the functions of `arity`
//! arguments (any number for `tuple()`) with values in `codomain`. A
//! declared undefined function is a symbol in such a set (`Function("q1")`
//! is the symbol `q1` with domain `Functions(Complexes, tuple())`), so it
//! shares the symbol table: identity by name and decorations, `NameConflict`
//! on a clash, and saving with its domain. Applying it (`q1(t)`) gives an
//! application node whose facts are the codomain's (the application-facts
//! hook below).
//!
//! Members are functions, not numbers: they have no number facts.

use verin_kernel::{
    BuiltinFunction, Construction, Ctx, Decorations, Error, ErrorKind, Expr, Facts,
    FunctionDescriptor, FunctionProperties, NodeView, RegistrationError, RegistryBuilder,
    RuleOutcome,
};

/// The set's registered name.
pub(crate) const NAME: &str = "Functions";

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.function(FunctionDescriptor {
        name: NAME.into(),
        decorations: Decorations::default(),
        arity: Some(2),
        properties: FunctionProperties::default(),
        construct: Some(construct),
        facts: None,
    })?;
    Ok(())
}

/// Checks that the codomain is a set and the arity a natural number or
/// `tuple()`.
fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let &[codomain, arity] = construction.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    crate::domain::facts(ctx, codomain).map_err(|_| {
        invalid(
            "codomain",
            "a function's codomain must be a set, such as Reals",
        )
    })?;
    if read_arity(ctx, arity)?.is_none() && !is_any_arity(ctx, arity)? {
        return Err(invalid(
            "arity",
            "a function's arity must be a natural number, or tuple() for any number of arguments",
        ));
    }
    Ok(RuleOutcome::Keep)
}

pub(crate) fn invalid(parameter: &str, message: impl Into<String>) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message,
    )
}

fn read_arity(ctx: &Ctx<'_>, arity: Expr) -> Result<Option<usize>, Error> {
    Ok(match ctx.view(arity)? {
        NodeView::Integer(n) => n.to_i64().and_then(|n| usize::try_from(n).ok()),
        _ => None,
    })
}

fn is_any_arity(ctx: &Ctx<'_>, arity: Expr) -> Result<bool, Error> {
    Ok(matches!(
        ctx.view(arity)?,
        NodeView::Call { function, arguments } if function == BuiltinFunction::Tuple.id() && arguments.is_empty()
    ))
}

/// The codomain and arity (`None`: any) of a `Functions` set, or `None` if
/// `set` is not one.
pub(crate) fn function_space(
    ctx: &Ctx<'_>,
    set: Expr,
) -> Result<Option<(Expr, Option<usize>)>, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(set)?
    else {
        return Ok(None);
    };
    if Some(function) != ctx.registry().function(NAME) {
        return Ok(None);
    }
    let &[codomain, arity] = arguments else {
        return Ok(None);
    };
    Ok(Some((codomain, read_arity(ctx, arity)?)))
}

/// Members of a function space are functions: no number facts.
pub(crate) fn member_facts() -> Facts {
    Facts::default()
}

/// The application-facts hook: `f(u₁, ..., uₖ)` for a head declared in
/// `Functions(codomain, arity)` (a symbol, or a derived function whose
/// facts name such a set) has the codomain's facts; a declared arity must
/// be met. Any other head gives no facts.
pub(crate) fn application_facts(
    ctx: &Ctx<'_>,
    head: Expr,
    arguments: &[Expr],
) -> Result<Facts, Error> {
    let Some(set) = ctx.facts(head)?.domain.custom else {
        return Ok(Facts::default());
    };
    let Some((codomain, arity)) = function_space(ctx, set)? else {
        return Ok(Facts::default());
    };
    if let Some(arity) = arity
        && arity != arguments.len()
    {
        let plural = if arity == 1 { "" } else { "s" };
        let name = match ctx.view(head)? {
            NodeView::Symbol(id) => format!("'{}'", ctx.symbol_definition(id)?.name),
            _ => "this function".into(),
        };
        return Err(invalid(
            "arguments",
            format!(
                "{name} takes {arity} argument{plural} but was given {}",
                arguments.len()
            ),
        ));
    }
    crate::domain::facts(ctx, codomain)
}
