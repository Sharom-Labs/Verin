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
    let Some(&first) = expressions.first() else {
        return Ok(true);
    };
    let Some(Domain {
        requirements,
        applications,
        logarithms,
    }) = domain(ctx, first, expressions)?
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
    Ok(domain(ctx, expression, &[expression])?.is_some_and(|d| d.requirements.is_empty()))
}

struct Domain {
    requirements: Vec<Expr>,
    applications: bool,
    logarithms: bool,
}

fn domain(ctx: &Ctx<'_>, first: Expr, expressions: &[Expr]) -> Result<Option<Domain>, Error> {
    let mut pending: Buffer<Expr, 16> = Buffer::new(first);
    pending.extend_from_slice(expressions);
    let mut seen = IdSet::default();
    let mut requirements = Vec::new();
    let mut applications = false;
    let mut logarithms = false;
    let mut total_key = None;
    while let Some(expression) = pending.pop() {
        let view = ctx.view(expression)?;
        // Leaves need no visit record: they add nothing.
        if matches!(
            view,
            NodeView::Symbol(_) | NodeView::Slot(_) | NodeView::Integer(_) | NodeView::Rational(_)
        ) {
            continue;
        }
        if !seen.insert(expression) {
            continue;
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
                    if !facts::nonzero(ctx.facts(base)?.bits) && !facts::nonnegative(exponent) {
                        if !exponent.contains(FactBits::NEGATIVE) {
                            return Ok(None);
                        }
                        requirements.push(base);
                    }
                } else if function == BuiltinFunction::Log.id()
                    && facts::nonzero(ctx.facts(arguments[0])?.bits)
                {
                    // The principal logarithm is defined wherever its
                    // argument is nonzero: `log(3)^0` is `1`.
                    logarithms = true;
                } else if function != BuiltinFunction::Add.id()
                    && function != BuiltinFunction::Multiply.id()
                {
                    // A total function's call, as a declared function's
                    // below: defined wherever its arguments are.
                    if !total(ctx, function, &mut total_key)
                        || !ctx
                            .facts(expression)?
                            .domain
                            .standard
                            .contains(StandardDomain::COMPLEXES)
                    {
                        return Ok(None);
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
            _ => return Ok(None),
        }
    }
    Ok(Some(Domain {
        requirements,
        applications,
        logarithms,
    }))
}

/// Whether `function` carries the [`TOTAL`](crate::TOTAL) property. The
/// key is looked up by name once per walk, on the first call that asks.
fn total(ctx: &Ctx<'_>, function: FunctionId, key: &mut Option<Option<PropertyKey>>) -> bool {
    let key = *key.get_or_insert_with(|| ctx.registry().property_key(crate::TOTAL));
    key.is_some_and(|key| matches!(ctx.property(function, key), Some(PropertyValue::Flag(true))))
}
