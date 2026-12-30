//! Sets of solutions: `FiniteSet(e₁, …)`, `union(s₁, …)`, and
//! `ImageSet(element, n₁, …)`.
//!
//! - `FiniteSet` lists its members in the order given (the order a solver
//!   found them in, which is deterministic), each once: an argument
//!   identical to an earlier one is dropped. `FiniteSet()` is the empty
//!   set. Two orders are two nodes; equality of sets is a decision, not
//!   node identity (no value order for algebraic numbers at construction).
//! - `union` flattens nested unions, merges its finite sets into the
//!   first one's position, and drops empty ones; a lone set is itself and
//!   no set is `FiniteSet()`.
//! - `ImageSet(element, n₁, …, nₖ)` is `{element : n₁ ∈ D₁, …}`, each `nᵢ`
//!   a symbol ranging over its declared domain `Dᵢ` (`{n·π : n ∈ ℤ}` for an
//!   integer symbol `n`). An optional final condition restricts the parameter
//!   values. Guards on the element are local to the image.

use verin_kernel::{
    BuiltinFunction as F, Construction, Ctx, Decorations, Error, ErrorKind, Expr,
    FunctionDescriptor, FunctionProperties, NodeView, PropertyValue, RegistrationError,
    RegistryBuilder, RuleOutcome, SymbolBinding,
};

pub const FINITE_SET: &str = "FiniteSet";
pub const UNION: &str = "union";
pub const IMAGE_SET: &str = "ImageSet";

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    let container = builder.property_key(verin_core_functions::DEFINED_WITH_ARGUMENTS);
    let id = builder.function(FunctionDescriptor {
        name: FINITE_SET.into(),
        decorations: Decorations::default(),
        arity: None,
        properties: FunctionProperties::default(),
        construct: Some(finite_set),
        facts: None,
    })?;
    builder.function_property(id, container, PropertyValue::Flag(true))?;
    let id = builder.function(FunctionDescriptor {
        name: UNION.into(),
        decorations: Decorations::default(),
        arity: None,
        properties: FunctionProperties::default(),
        construct: Some(union),
        facts: None,
    })?;
    builder.function_property(id, container, PropertyValue::Flag(true))?;
    builder.function(FunctionDescriptor {
        name: IMAGE_SET.into(),
        decorations: Decorations::default(),
        arity: None,
        properties: FunctionProperties {
            keeps_argument_guards: true,
            binds_symbols: Some(SymbolBinding::AfterElement),
            ..FunctionProperties::default()
        },
        construct: Some(image_set),
        facts: None,
    })?;
    Ok(())
}

fn finite_set(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let arguments = construction.arguments();
    let mut kept: Vec<Expr> = Vec::with_capacity(arguments.len());
    for &argument in arguments {
        if !kept.contains(&argument) {
            kept.push(argument);
        }
    }
    Ok(if kept.len() == arguments.len() {
        RuleOutcome::Keep
    } else {
        RuleOutcome::Rebuild(kept)
    })
}

fn union(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let registry = ctx.registry();
    let (Some(finite), Some(union)) = (registry.function(FINITE_SET), registry.function(UNION))
    else {
        return Ok(RuleOutcome::Keep);
    };
    let mut changed = false;
    let mut parts: Vec<Expr> = Vec::new();
    let mut members: Vec<Expr> = Vec::new();
    let mut finite_at: Option<usize> = None;
    let mut pending: Vec<Expr> = construction.arguments().to_vec();
    pending.reverse();
    while let Some(part) = pending.pop() {
        match ctx.view(part)? {
            NodeView::Call {
                function,
                arguments,
            } if function == union => {
                changed = true;
                pending.extend(arguments.iter().rev());
            }
            NodeView::Call {
                function,
                arguments,
            } if function == finite => {
                if finite_at.is_some() || arguments.is_empty() {
                    changed = true;
                }
                if finite_at.is_none() && !arguments.is_empty() {
                    finite_at = Some(parts.len());
                    parts.push(part);
                }
                members.extend_from_slice(arguments);
            }
            _ => {
                if parts.contains(&part) {
                    changed = true;
                } else {
                    parts.push(part);
                }
            }
        }
    }
    if !changed && parts.len() > 1 {
        return Ok(RuleOutcome::Keep);
    }
    if let Some(at) = finite_at {
        parts[at] = ctx.construct(finite, &members)?;
    }
    Ok(match parts.len() {
        0 => RuleOutcome::Replace(ctx.construct(finite, &[])?),
        1 => RuleOutcome::Replace(parts[0]),
        _ => RuleOutcome::Rebuild(parts),
    })
}

pub(crate) fn is_condition(ctx: &Ctx<'_>, mut e: Expr) -> Result<bool, Error> {
    while let NodeView::Guarded { value, .. } = ctx.view(e)? {
        e = value;
    }
    Ok(matches!(ctx.view(e)?, NodeView::Call { function, .. } if [
        F::True, F::False, F::And, F::Or, F::Not, F::Implies, F::Equal, F::NotEqual,
        F::Less, F::LessOrEqual, F::Greater, F::GreaterOrEqual, F::Element, F::Exists, F::ForAll,
    ].iter().any(|op| op.id() == function)))
}

fn image_set(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let arguments = construction.arguments();
    let invalid = |parameter: &str, message: &str| {
        Error::new(
            ErrorKind::InvalidArgument {
                parameter: parameter.into(),
            },
            message,
        )
    };
    let Some((&element, rest)) = arguments.split_first() else {
        return Err(invalid(
            "element",
            "use ImageSet(element, t, where=condition)",
        ));
    };
    let mut symbols = rest;
    let mut condition = None;
    if let Some((&last, before)) = rest.split_last()
        && is_condition(ctx, last)?
    {
        symbols = before;
        condition = Some(last);
    }
    if symbols.is_empty() {
        return Err(invalid(
            "parameters",
            "an ImageSet takes at least one parameter symbol",
        ));
    }
    for (i, &symbol) in symbols.iter().enumerate() {
        if !matches!(ctx.view(symbol)?, NodeView::Symbol(_)) || symbols[..i].contains(&symbol) {
            return Err(invalid(
                "parameters",
                "an ImageSet ranges over distinct symbols, each over its declared domain",
            ));
        }
    }
    if let Some(condition) = condition {
        let terms = match ctx.view(condition)? {
            NodeView::Call {
                function,
                arguments,
            } if function == F::And.id() => arguments,
            _ => std::slice::from_ref(&condition),
        };
        // Where all expression guards are already listed in `where`, keep
        // them once, scoped to the parameter, rather than on the tuple too.
        if let NodeView::Guarded { value, conditions } = ctx.view(element)?
            && conditions.iter().all(|c| terms.contains(c))
        {
            let mut rebuilt = arguments.to_vec();
            rebuilt[0] = value;
            return Ok(RuleOutcome::Rebuild(rebuilt));
        }
    }
    Ok(RuleOutcome::Keep)
}
