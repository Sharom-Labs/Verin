use crate::buffer::Buffer;
use crate::facts;
use verin_arithmetic::Integer;
use verin_kernel::{
    BuiltinFunction, Construction, Ctx, Error, ErrorKind, Expr, FactBits, FunctionId, IdSet,
    NodeView, PropertyKey, PropertyValue, StandardDomain,
};

pub fn require_nonzero(construction: &mut Construction<'_, '_>, base: Expr) -> Result<(), Error> {
    let ctx = construction.ctx();
    let bits = ctx.facts(base)?.bits;
    if facts::nonzero(bits) {
        return Ok(());
    }
    let condition = ctx.construct_builtin(
        BuiltinFunction::NotEqual,
        &[base, ctx.integer(Integer::ZERO)?],
    )?;
    if bits.contains(FactBits::ZERO) {
        return Err(Error::new(
            ErrorKind::Undefined {
                condition: Some(condition),
            },
            "zero cannot be raised to a negative exponent",
        ));
    }
    construction.require(condition);
    Ok(())
}

/// Before dropping an entire subtree, recover domains implicit in its syntax.
/// Stage requirements: an unknown domain vetoes the whole erasure, and must
/// not leave a speculative guard behind. Visit shared subexpressions once.
pub fn preserve(
    construction: &mut Construction<'_, '_>,
    expressions: &[Expr],
) -> Result<bool, Error> {
    let ctx = construction.ctx();
    let Some((&first, rest)) = expressions.split_first() else {
        return Ok(true);
    };
    let Some(Domain {
        requirements,
        applications,
        logarithms,
        ..
    }) = domain(ctx, first, rest, false, None)?
    else {
        return Ok(false);
    };
    if !requirements.is_empty() {
        construction.cite("Verin.Rules.nonpositiveDomain");
    }
    if applications {
        construction.cite("Verin.Rules.applicationDomain");
    }
    if logarithms {
        construction.cite("Verin.Rules.logDomain");
    }
    // D(t) composes the local domain steps over the erased trees.
    construction.cite("Verin.Rules.binaryDomain");
    construction.cite("Verin.Rules.powerDomain");
    for base in requirements {
        require_nonzero(construction, base)?;
    }
    Ok(true)
}

/// Whether dropping this value needs no additional definedness conditions.
pub(crate) fn defined(ctx: &Ctx<'_>, expression: Expr) -> Result<bool, Error> {
    defined_under(ctx, expression, &[])
}

/// Defined after preceding ordered tests have proved some bases nonzero.
pub(crate) fn defined_under(
    ctx: &Ctx<'_>,
    expression: Expr,
    nonzero: &[Expr],
) -> Result<bool, Error> {
    if matches!(
        ctx.view(expression)?,
        NodeView::Symbol(_) | NodeView::Slot(_) | NodeView::Integer(_) | NodeView::Rational(_)
    ) {
        return Ok(true);
    }
    Ok(domain(ctx, expression, &[], false, Some(nonzero))?.is_some())
}

struct Domain {
    requirements: Vec<Expr>,
    opaque: Vec<Expr>,
    conditions: Vec<Expr>,
    applications: bool,
    logarithms: bool,
}

fn domain(
    ctx: &Ctx<'_>,
    first: Expr,
    expressions: &[Expr],
    retain_opaque: bool,
    known_nonzero: Option<&[Expr]>,
) -> Result<Option<Domain>, Error> {
    let mut pending: Buffer<Expr, 16> = Buffer::new(first);
    pending.push(first);
    pending.extend_from_slice(expressions);
    let mut seen = IdSet::default();
    let mut inline_seen = Buffer::<Expr, 8>::new(first);
    let mut use_inline_seen = known_nonzero.is_some();
    let mut requirements = Vec::new();
    let mut opaque = Vec::new();
    let mut conditions = Vec::new();
    let mut applications = false;
    let mut logarithms = false;
    let mut total_key = None;
    let mut total_on_reals_key = None;
    let mut constant_key = None;
    while let Some(expression) = pending.pop() {
        let view = ctx.view(expression)?;
        // Leaves need no visit record: they add nothing.
        if matches!(
            view,
            NodeView::Symbol(_) | NodeView::Slot(_) | NodeView::Integer(_) | NodeView::Rational(_)
        ) {
            continue;
        }
        if use_inline_seen && inline_seen.as_slice().len() < 8 {
            if inline_seen.as_slice().contains(&expression) {
                continue;
            }
            inline_seen.push(expression);
        } else {
            if use_inline_seen {
                use_inline_seen = false;
                while let Some(visited) = inline_seen.pop() {
                    seen.insert(visited);
                }
            }
            if !seen.insert(expression) {
                continue;
            }
        }
        ctx.check()?;
        match view {
            NodeView::Symbol(_)
            | NodeView::Slot(_)
            | NodeView::Integer(_)
            | NodeView::Rational(_) => {}
            NodeView::Call {
                function,
                arguments,
            } => {
                if function == BuiltinFunction::Power.id() {
                    let base = arguments[0];
                    let exponent = ctx.facts(arguments[1])?.bits;
                    if !facts::nonnegative(exponent)
                        && !facts::nonzero(ctx.facts(base)?.bits)
                        && !known_nonzero.is_some_and(|known| known.contains(&base))
                    {
                        if known_nonzero.is_some() {
                            return Ok(None);
                        }
                        if !exponent.contains(FactBits::NEGATIVE) {
                            if !retain_opaque {
                                return Ok(None);
                            }
                            opaque.push(expression);
                            continue;
                        }
                        requirements.push(base);
                    }
                } else if function == BuiltinFunction::Log.id() && arguments.len() == 1 {
                    // The unary principal logarithm is defined exactly
                    // where its argument is defined and is not zero.
                    let argument = arguments[0];
                    if !facts::nonzero(ctx.facts(argument)?.bits)
                        && !known_nonzero.is_some_and(|known| known.contains(&argument))
                    {
                        if !retain_opaque {
                            return Ok(None);
                        }
                        requirements.push(argument);
                    }
                    logarithms = true;
                } else if function != BuiltinFunction::Add.id()
                    && function != BuiltinFunction::Multiply.id()
                {
                    // A finite constant such as a canonical indexed root
                    // does not depend on the definedness of its data arguments.
                    let key = *constant_key
                        .get_or_insert_with(|| ctx.registry().property_key("constant_enclosure"));
                    if key.is_some_and(|key| {
                        matches!(ctx.property(function, key), Some(PropertyValue::Native(_)))
                    }) && ctx.facts(expression)?.is_finite_scalar()
                    {
                        continue;
                    }
                    // A total function's call, as a declared function's
                    // below: defined wherever its arguments are.
                    let total = has_domain_property(ctx, function, crate::TOTAL, &mut total_key)
                        || (has_domain_property(
                            ctx,
                            function,
                            crate::TOTAL_ON_REALS,
                            &mut total_on_reals_key,
                        ) && match arguments {
                            [argument] => {
                                let source = ctx.facts(*argument)?;
                                facts::eligible(&source) && facts::real(&source)
                            }
                            _ => false,
                        });
                    if !total
                        || !ctx
                            .facts(expression)?
                            .domain
                            .standard
                            .contains(StandardDomain::COMPLEXES)
                    {
                        if !retain_opaque {
                            return Ok(None);
                        }
                        opaque.push(expression);
                        continue;
                    }
                    applications = true;
                }
                pending.extend_from_slice(arguments);
            }
            // A call of a declared function (or of a derivative of one) is
            // a finite complex value wherever its arguments are defined:
            // the function is total, as `f : ℂ → ℂ` in Lean.
            NodeView::Apply { arguments, .. }
                if ctx
                    .facts(expression)?
                    .domain
                    .standard
                    .contains(StandardDomain::COMPLEXES) =>
            {
                applications = true;
                pending.extend_from_slice(arguments);
            }
            NodeView::Guarded {
                value,
                conditions: guards,
            } if retain_opaque => {
                conditions.extend_from_slice(guards);
                pending.push(value);
            }
            _ if retain_opaque => opaque.push(expression),
            _ => return Ok(None),
        }
    }
    Ok(Some(Domain {
        requirements,
        opaque,
        conditions,
        applications,
        logarithms,
    }))
}

/// Guards needed after a strict operation rebuilds values in a generator ring.
/// Input and output slices are values that must all be defined (for example,
/// the entries of an explicit matrix). Do not inspect conditionally evaluated
/// children of an opaque call to infer that their domains are preserved.
/// For an erased opaque value with an unknown domain, reflexive equality is
/// the condition that the value exists, not an unconditional tautology.
pub fn generator_guards(
    ctx: &Ctx<'_>,
    input: &[Expr],
    output: &[Expr],
) -> Result<Vec<Expr>, Error> {
    let read = |expressions: &[Expr]| {
        let Some((&first, rest)) = expressions.split_first() else {
            return Ok(None);
        };
        domain(ctx, first, rest, true, None)
    };
    let Some(source) = read(input)? else {
        return Ok(Vec::new());
    };
    if source.requirements.is_empty() && source.opaque.is_empty() && source.conditions.is_empty() {
        return Ok(Vec::new());
    }
    let target = read(output)?;
    let mut guards = Vec::new();
    for condition in source.conditions {
        if !target
            .as_ref()
            .is_some_and(|d| d.conditions.contains(&condition))
        {
            guards.push(condition);
        }
    }
    for base in source.requirements {
        if !target
            .as_ref()
            .is_some_and(|d| d.requirements.contains(&base))
        {
            let condition = ctx.claim_call(
                BuiltinFunction::NotEqual,
                &[base, ctx.integer(Integer::ZERO)?],
            )?;
            if !target
                .as_ref()
                .is_some_and(|d| d.conditions.contains(&condition))
            {
                guards.push(condition);
            }
        }
    }
    for part in source.opaque {
        if !target.as_ref().is_some_and(|d| d.opaque.contains(&part)) {
            let condition = ctx.claim_call(BuiltinFunction::Equal, &[part, part])?;
            if !target
                .as_ref()
                .is_some_and(|d| d.conditions.contains(&condition))
            {
                guards.push(condition);
            }
        }
    }
    Ok(guards)
}

/// Each property key is looked up by name once per walk, on demand.
fn has_domain_property(
    ctx: &Ctx<'_>,
    function: FunctionId,
    property: &str,
    key: &mut Option<Option<PropertyKey>>,
) -> bool {
    let key = *key.get_or_insert_with(|| ctx.registry().property_key(property));
    key.is_some_and(|key| matches!(ctx.property(function, key), Some(PropertyValue::Flag(true))))
}
