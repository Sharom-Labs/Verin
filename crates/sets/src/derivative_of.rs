//! `derivative_of(f, i)`: the partial derivative `∂ᵢf` of a function value
//! with respect to its `i`-th argument (counted from 1, as `∂₁f` is
//! written), used as the head of an application: `q1(t).derivative(t)` is
//! `derivative_of(q1, 1)(t)`, printed `q1′(t)`. Higher orders nest
//! (`derivative_of(derivative_of(q1, 1), 1)` is `q1″`).
//!
//! Mixed partials commute (undefined functions are taken smooth wherever
//! the claim speaks: complex-differentiable in each argument is jointly
//! holomorphic by Hartogs' theorem, so the mixed partials agree; along the
//! reals the claim needs twice continuous differentiability), so nesting
//! is kept in one order: inner indices never exceed outer ones.
//!
//! Facts: `∂ᵢf` lies in the function space of `f` with codomain `Reals` if
//! `f`'s values are (extended) real, `Complexes` otherwise: a derivative
//! that exists is finite, and real for a real-valued function (along a
//! real argument a difference quotient of reals; along a complex one a
//! real-valued holomorphic function is locally constant).
//!
//! It lives with the function spaces rather than with the derivative engine
//! in `verin-calculus`, which calls it only on its cold paths.

use verin_kernel::{
    Construction, Ctx, Decorations, Error, Expr, Facts, FunctionDescriptor, FunctionId,
    FunctionProperties, Integer, NodeView, PropertyValue, RegistrationError, RegistryBuilder,
    RuleOutcome, StandardDomain,
};

/// The function's registered name.
pub const NAME: &str = "derivative_of";

/// The name of the function spaces, `Functions(codomain, arity)`.
const FUNCTIONS: &str = "Functions";

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    let id = builder.function(FunctionDescriptor {
        name: NAME.into(),
        decorations: Decorations::default(),
        arity: Some(2),
        properties: FunctionProperties::default(),
        construct: Some(construct),
        facts: Some(facts),
    })?;
    // A function value: the call names a function, defined or not at a point.
    let container = builder.property_key(verin_core_functions::DEFINED_WITH_ARGUMENTS);
    builder.function_property(id, container, PropertyValue::Flag(true))
}

/// The registered identifier.
pub fn id(ctx: &Ctx<'_>) -> Result<FunctionId, Error> {
    ctx.registry()
        .function(NAME)
        .ok_or_else(|| crate::functions::invalid("expression", "derivative_of is not registered"))
}

/// `derivative_of(function, index)`.
pub fn build(ctx: &Ctx<'_>, function: Expr, index: usize) -> Result<Expr, Error> {
    let index = ctx.integer(Integer::from_i64(index as i64))?;
    ctx.construct(id(ctx)?, &[function, index])
}

/// The function and index of a `derivative_of` call, or `None`.
pub fn read(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(Expr, usize)>, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if ctx
        .registry()
        .function_descriptor(function)
        .map(|d| d.name.as_str())
        != Some(NAME)
    {
        return Ok(None);
    }
    let &[inner, index] = arguments else {
        return Ok(None);
    };
    Ok(index_of(ctx, index)?.map(|index| (inner, index)))
}

fn index_of(ctx: &Ctx<'_>, index: Expr) -> Result<Option<usize>, Error> {
    Ok(match ctx.view(index)? {
        NodeView::Integer(n) => n
            .to_i64()
            .filter(|&n| n >= 1)
            .and_then(|n| usize::try_from(n).ok()),
        _ => None,
    })
}

/// The codomain and arity (`None`: any) of a function value's declared
/// space, or `None` if it has none.
pub fn function_space(
    ctx: &Ctx<'_>,
    function: Expr,
) -> Result<Option<(Expr, Option<usize>)>, Error> {
    let Some(set) = ctx.facts(function)?.domain.custom else {
        return Ok(None);
    };
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(set)?
    else {
        return Ok(None);
    };
    if ctx.registry().function(FUNCTIONS) != Some(function) {
        return Ok(None);
    }
    let &[codomain, arity] = arguments else {
        return Ok(None);
    };
    let arity = match ctx.view(arity)? {
        NodeView::Integer(n) => n.to_i64().and_then(|n| usize::try_from(n).ok()),
        _ => None,
    };
    Ok(Some((codomain, arity)))
}

/// Whether `e` is a function value with a declared space (`Function("q")`).
pub fn is_declared_function(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(function_space(ctx, e)?.is_some())
}

/// Checks the index (a positive integer, at most a declared arity) and
/// keeps nested partials in order: `∂ⱼ∂ᵢf` with `i > j` becomes `∂ᵢ∂ⱼf`.
fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let &[function, index] = construction.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let Some(position) = index_of(ctx, index)? else {
        return Err(crate::functions::invalid(
            "index",
            "derivative_of takes a function and the position of an argument, counted from 1",
        ));
    };
    if let Some((_, Some(arity))) = function_space(ctx, function)?
        && position > arity
    {
        return Err(crate::functions::invalid(
            "index",
            format!("this function takes {arity} arguments, so there is no argument {position}"),
        ));
    }
    if let Some((inner, inner_position)) = read(ctx, function)?
        && inner_position > position
    {
        let swapped = build(ctx, build(ctx, inner, position)?, inner_position)?;
        return Ok(RuleOutcome::Replace(swapped));
    }
    Ok(RuleOutcome::Keep)
}

/// `∂ᵢf` is in `f`'s function space, with a real codomain if `f`'s values
/// are finite reals and a complex one if they are finite complex numbers.
/// Values that may be infinite (an `ExtendedReals` codomain) give the
/// matching extended codomain; a codomain with no number facts, none.
fn facts(ctx: &Ctx<'_>, _: FunctionId, arguments: &[Expr]) -> Facts {
    derived_facts(ctx, arguments).unwrap_or_default()
}

fn derived_facts(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<Facts, Error> {
    let Some(&function) = arguments.first() else {
        return Ok(Facts::default());
    };
    let Some(set) = ctx.facts(function)?.domain.custom else {
        return Ok(Facts::default());
    };
    let Some((codomain, _)) = function_space(ctx, function)? else {
        return Ok(Facts::default());
    };
    let NodeView::Call {
        arguments: space, ..
    } = ctx.view(set)?
    else {
        return Ok(Facts::default());
    };
    // A finite codomain gives finite derivatives; an extended one (values
    // that may be infinite) is not narrowed: its derivative's values are
    // claimed only in the matching extended set.
    let Some(codomain) = ctx.domain_facts(codomain)? else {
        return Ok(Facts::default());
    };
    let standard = codomain.domain.standard;
    let name = if codomain.is_finite_scalar() {
        if standard.contains(StandardDomain::REALS) {
            "Reals"
        } else {
            "Complexes"
        }
    } else if standard.contains(StandardDomain::EXTENDED_REALS) {
        "ExtendedReals"
    } else if standard.contains(StandardDomain::EXTENDED_COMPLEXES) {
        "ExtendedComplexes"
    } else {
        return Ok(Facts::default());
    };
    let Some(derived) = ctx.registry().function(name) else {
        return Ok(Facts::default());
    };
    let derived = ctx.construct(derived, &[])?;
    let space_function = ctx
        .registry()
        .function(FUNCTIONS)
        .ok_or_else(|| crate::functions::invalid("expression", "Functions is not registered"))?;
    let derived_set = ctx.construct(space_function, &[derived, space[1]])?;
    let mut facts = ctx.domain_facts(derived_set)?.unwrap_or_default();
    facts.domain.custom = Some(derived_set);
    Ok(facts)
}

/// Whether `head` can be differentiated through: a symbol (an undefined
/// function) or a `derivative_of` of one.
pub fn is_differentiable_head(ctx: &Ctx<'_>, head: Expr) -> Result<bool, Error> {
    let mut current = head;
    loop {
        match ctx.view(current)? {
            NodeView::Symbol(_) => return Ok(true),
            _ => match read(ctx, current)? {
                Some((inner, _)) => current = inner,
                None => return Ok(false),
            },
        }
    }
}
