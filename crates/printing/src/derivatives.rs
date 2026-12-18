//! Derivatives of undefined functions as heads: `derivative_of(f, i)`
//! (registered by calculus) applied to arguments prints `f′(t)` when the
//! call has one argument and `∂₁f(x, y)` otherwise; the head alone keeps
//! its plain call form, `derivative_of(f, 1)`.

use verin_kernel::{Ctx, Error, Expr, NodeView};

/// The registered name of the derivative head.
const DERIVATIVE_OF: &str = "derivative_of";

/// A nest of `derivative_of` around a base function: the base, and the
/// argument positions from the outermost derivative in.
pub(crate) struct Partials {
    pub(crate) base: Expr,
    pub(crate) positions: Vec<u64>,
}

impl Partials {
    /// Whether every derivative is along the first argument of a function
    /// called with one argument, so primes say it all.
    pub(crate) fn primes(&self, arguments: usize) -> Option<usize> {
        (arguments == 1 && self.positions.iter().all(|&p| p == 1)).then_some(self.positions.len())
    }
}

/// The partials of `head`, or `None` if it is not a `derivative_of` call.
pub(crate) fn partials(ctx: &Ctx<'_>, head: Expr) -> Result<Option<Partials>, Error> {
    let Some(function) = ctx.registry().function(DERIVATIVE_OF) else {
        return Ok(None);
    };
    let mut positions = Vec::new();
    let mut current = head;
    loop {
        match ctx.view(current)? {
            NodeView::Call {
                function: f,
                arguments: &[inner, position],
            } if f == function => {
                let NodeView::Integer(position) = ctx.view(position)? else {
                    return Ok(None);
                };
                let Some(position) = position.to_i64().and_then(|p| u64::try_from(p).ok()) else {
                    return Ok(None);
                };
                positions.push(position);
                current = inner;
            }
            _ => break,
        }
    }
    Ok((!positions.is_empty()).then_some(Partials {
        base: current,
        positions,
    }))
}

/// `′`, `″`, `‴`, `⁗`, then repeated `′`: what the parser reads back.
pub(crate) fn write_primes(count: usize, out: &mut String) {
    match count {
        1 => out.push('′'),
        2 => out.push('″'),
        3 => out.push('‴'),
        4 => out.push('⁗'),
        _ => out.extend(std::iter::repeat_n('′', count)),
    }
}
