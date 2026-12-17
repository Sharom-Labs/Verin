//! Sets of solutions: `FiniteSet(e₁, …)`, `Union(s₁, …)`, and
//! `ImageSet(element, n₁, …)`.
//!
//! - `FiniteSet` lists its members in the order given (the order a solver
//!   found them in, which is deterministic), each once: an argument
//!   identical to an earlier one is dropped. `FiniteSet()` is the empty
//!   set. Two orders are two nodes; equality of sets is a decision, not
//!   node identity (no value order for algebraic numbers at construction).
//! - `Union` flattens nested unions, merges its finite sets into the
//!   first one's position, and drops empty ones; a lone set is itself and
//!   no set is `FiniteSet()`.
//! - `ImageSet(element, n₁, …, nₖ)` is `{element : n₁ ∈ D₁, …}`, each `nᵢ`
//!   a symbol ranging over its declared domain `Dᵢ` (`{n·π : n ∈ ℤ}` for an
//!   integer symbol `n`). It binds the `nᵢ`, so guards on the element stay
//!   on it.

use cedar_kernel::{
    Construction, Decorations, Error, ErrorKind, Expr, FunctionDescriptor, FunctionProperties,
    NodeView, RegistrationError, RegistryBuilder, RuleOutcome,
};

pub const FINITE_SET: &str = "FiniteSet";
pub const UNION: &str = "Union";
pub const IMAGE_SET: &str = "ImageSet";

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.function(FunctionDescriptor {
        name: FINITE_SET.into(),
        decorations: Decorations::default(),
        arity: None,
        properties: FunctionProperties::default(),
        construct: Some(finite_set),
        facts: None,
    })?;
    builder.function(FunctionDescriptor {
        name: UNION.into(),
        decorations: Decorations::default(),
        arity: None,
        properties: FunctionProperties::default(),
        construct: Some(union),
        facts: None,
    })?;
    builder.function(FunctionDescriptor {
        name: IMAGE_SET.into(),
        decorations: Decorations::default(),
        arity: None,
        properties: FunctionProperties {
            keeps_argument_guards: true,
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

fn image_set(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let arguments = construction.arguments();
    if arguments.len() < 2 {
        return Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "symbols".into(),
            },
            "an ImageSet takes an element and at least one symbol it ranges over",
        ));
    }
    for &symbol in &arguments[1..] {
        if !matches!(ctx.view(symbol)?, NodeView::Symbol(_)) {
            return Err(Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "symbols".into(),
                },
                "an ImageSet ranges over symbols, each over its declared domain",
            ));
        }
    }
    Ok(RuleOutcome::Keep)
}
