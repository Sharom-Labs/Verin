//! Relations that the polynomial generator reader does not represent.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, IdSet, NodeView};

use crate::convert::Generators;

/// Collect nonnumeric subexpressions of a base or another generator. A shared
/// symbol or opaque expression can tie a composite root to another generator.
fn support(ctx: &Ctx<'_>, e: Expr) -> Result<IdSet<Expr>, Error> {
    let mut seen = IdSet::default();
    let mut pending = vec![e];
    while let Some(e) = pending.pop() {
        ctx.check()?;
        let node = ctx.view(e)?;
        if matches!(node, NodeView::Integer(_) | NodeView::Rational(_)) || !seen.insert(e) {
            continue;
        }
        match node {
            NodeView::Call { arguments, .. } => pending.extend(arguments),
            NodeView::Apply { head, arguments } => {
                pending.push(head);
                pending.extend(arguments);
            }
            NodeView::Guarded { value, conditions } => {
                pending.push(value);
                pending.extend(conditions);
            }
            NodeView::Lambda { body, .. } | NodeView::Operator { formula: body, .. } => {
                pending.push(body)
            }
            _ => {}
        }
    }
    Ok(seen)
}

fn number(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(matches!(
        ctx.view(e)?,
        NodeView::Integer(_) | NodeView::Rational(_)
    ))
}

fn rational_angle(ctx: &Ctx<'_>, angle: Expr) -> Result<bool, Error> {
    let Some(pi) = ctx.registry().function("pi") else {
        return Ok(false);
    };
    let is_pi = |e| -> Result<bool, Error> {
        Ok(matches!(ctx.view(e)?, NodeView::Call { function, arguments: [] } if function == pi))
    };
    if is_pi(angle)? {
        return Ok(true);
    }
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(angle)?
        && function == BuiltinFunction::Multiply.id()
    {
        let mut has_pi = false;
        for &term in arguments {
            if !has_pi && is_pi(term)? {
                has_pi = true;
            } else if !number(ctx, term)? {
                return Ok(false);
            }
        }
        return Ok(has_pi);
    }
    Ok(false)
}

fn opaque_algebraic(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(false);
    };
    if Some(function) == ctx.registry().function("root") {
        return Ok(true);
    }
    // Trigonometric functions at rational multiples of pi can have a
    // minimal polynomial even when construction leaves the call unevaluated.
    if let [angle] = arguments
        && let Some(descriptor) = ctx.registry().function_descriptor(function)
        && descriptor.decorations.is_empty()
        && matches!(
            descriptor.name.as_str(),
            "sin" | "cos" | "tan" | "cot" | "sec" | "csc"
        )
    {
        return rational_angle(ctx, *angle);
    }
    Ok(false)
}

pub(super) fn can_interact(ctx: &Ctx<'_>, generators: &Generators) -> Result<bool, Error> {
    for &generator in &generators.expressions {
        if opaque_algebraic(ctx, generator)? {
            return Ok(true);
        }
    }
    for (index, base, _, _) in generators.root_generators() {
        if matches!(
            ctx.view(base)?,
            NodeView::Integer(_) | NodeView::Rational(_) | NodeView::Symbol(_)
        ) {
            // Rational roots are handled in their field; a plain symbol
            // and its powers already share a generator with its root.
            continue;
        }
        let inside = support(ctx, base)?;
        for &e in &inside {
            if opaque_algebraic(ctx, e)?
                || matches!(ctx.view(e)?, NodeView::Call { function, arguments: [inner, power] }
                    if function == BuiltinFunction::Power.id()
                        && number(ctx, *inner)?
                        && matches!(ctx.view(*power)?, NodeView::Rational(q) if !q.is_integer()))
            {
                return Ok(true);
            }
        }
        for (other, &generator) in generators.expressions.iter().enumerate() {
            if other != index && support(ctx, generator)?.iter().any(|e| inside.contains(e)) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}
