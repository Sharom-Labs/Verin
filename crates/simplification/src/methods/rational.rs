//! `rational`: rational normalization of a whole arithmetic tree, through
//! the algebra's operations: `cancel` (lowest terms, every cancelled zero
//! kept as a guard) where the tree divides, `factor` where it is a sum
//! without division. The smaller result is proposed.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, NodeView, Value};

use super::Tools;
use crate::rewrite::Rewrite;

pub(crate) fn rational(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    root: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    if !root {
        return Ok(None);
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(node)?
    else {
        return Ok(None);
    };
    let is_sum = function == B::Add.id();
    if !is_sum && function != B::Multiply.id() && function != B::Power.id() {
        return Ok(None);
    }
    let mut candidates = Vec::new();
    if divides(ctx, node, &mut 0)? {
        candidates.push(Rewrite::new(operation(tools, "cancel", node)?, &[]));
    } else if is_sum && !(tools.measure.is_default() && primitive_affine_sum(ctx, arguments)?) {
        candidates.push(Rewrite::new(operation(tools, "factor", node)?, &[]));
    }
    tools.best(node, candidates)
}

/// A sum of distinct bare generators and integer constants has degree
/// one and content one in the rational factorizer's reading. Factoring
/// reconstructs the same sum: there is no common factor or cancellation.
/// Proof is about the formal reading, not independence of generator values.
fn primitive_affine_sum(ctx: &Ctx<'_>, terms: &[Expr]) -> Result<bool, Error> {
    // Short canonical sums are common. Decline on a longer sum rather than
    // allocating another table or repeating a large part of the reading.
    if terms.len() > 4 {
        return Ok(false);
    }
    let mut keys = [None; 4];
    let mut count = 0;
    for &term in terms {
        let key = match ctx.view(term)? {
            NodeView::Integer(_) => continue,
            NodeView::Symbol(_) => term,
            NodeView::Call { function, .. }
                if function == B::Add.id() || function == B::Multiply.id() =>
            {
                return Ok(false);
            }
            NodeView::Call {
                function,
                arguments: [base, power],
            } if function == B::Power.id() => {
                // In fraction mode the algebra reads an exact root as a
                // generator keyed by its base. Decline other exponents.
                if !matches!(ctx.view(*power)?, NodeView::Rational(q)
                    if q.numerator().to_i64() == Some(1)
                        && q.denominator().to_i64().is_some_and(|n| n > 1 && n <= i64::from(u32::MAX)))
                {
                    return Ok(false);
                }
                *base
            }
            NodeView::Call { function, .. } if function != B::Power.id() => term,
            _ => return Ok(false),
        };
        if keys[..count].contains(&Some(key)) || !ctx.facts(key)?.is_finite_scalar() {
            return Ok(false);
        }
        keys[count] = Some(key);
        count += 1;
    }
    Ok(count != 0)
}

fn operation(tools: &Tools<'_, '_>, name: &str, e: Expr) -> Result<Expr, Error> {
    let ctx = tools.ctx;
    let result = ctx
        .call_named(name, &[Value::Expr(e)])
        .and_then(|value| match value {
            Value::Expr(result) => ctx.force(result),
            _ => Ok(e),
        });
    match result {
        // An arithmetic tree can contain atoms the polynomial reader does
        // not admit (for example Gamma at an argument that might be a pole).
        // This proposal is optional; other methods can still simplify it.
        Err(error) if error.kind == ErrorKind::NotPolynomial => Ok(e),
        result => result,
    }
}

/// Whether a negative integer power occurs in the arithmetic tree.
fn divides(ctx: &Ctx<'_>, e: Expr, visited: &mut usize) -> Result<bool, Error> {
    super::checkpoint(ctx, *visited)?;
    *visited += 1;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(false);
    };
    if function == B::Power.id() {
        return Ok(
            matches!(ctx.view(arguments[1])?, NodeView::Integer(n) if n.is_negative())
                || divides(ctx, arguments[0], visited)?,
        );
    }
    if function == B::Add.id() || function == B::Multiply.id() {
        for &argument in arguments {
            if divides(ctx, argument, visited)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}
