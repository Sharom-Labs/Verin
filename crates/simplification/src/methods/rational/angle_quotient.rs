//! Recover the phase of a rational expression in several circular or
//! hyperbolic coordinates. The candidate is only a hint; the Euler checker
//! must prove equality and both domain inclusions before we return it.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FunctionId, NodeView};

use crate::rewrite::{Rewrite, integer, relation, small_integer, sum};

use super::Tools;

pub(super) fn recover(tools: &Tools<'_, '_>, input: Expr) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(input)?
    else {
        return Ok(None);
    };
    if function != B::Add.id() || arguments.len() < 3 {
        return Ok(None);
    }
    let mut scan = Coordinates {
        circular: [B::Sin.id(), B::Cos.id()],
        hyperbolic: tools.sinh.zip(tools.cosh).map(|(s, c)| [s, c]),
        angles: Vec::new(),
        poles: Vec::new(),
        pole_heads: 0,
        pair: None,
    };
    if !scan.visit(ctx, input, &mut 192)? || !(3..=4).contains(&scan.angles.len()) {
        return Ok(None);
    }
    let Some(pair) = scan.pair else {
        return Ok(None);
    };
    let zero = integer(ctx, 0)?;
    // The new quotient has the pole at the combined phase. Keep the
    // single-angle poles explicitly; the checker verifies that no other
    // source pole is lost and the candidate does not introduce any.
    let guards = scan
        .poles
        .into_iter()
        .map(|pole| relation(ctx, B::NotEqual, pole, zero))
        .collect::<Result<Vec<_>, _>>()?;
    let minus = integer(ctx, -1)?;
    let angle = sum(ctx, &scan.angles)?;
    let lo = ctx.construct(pair[0], &[angle])?;
    let hi = ctx.construct(pair[1], &[angle])?;
    if !ctx.facts(lo)?.is_finite_scalar() || !ctx.facts(hi)?.is_finite_scalar() {
        return Ok(None);
    }
    // For both coordinate pairs, test the quotient in the orientation(s)
    // actually present in the source; there is no angle-addition template.
    for (bit, denominator, numerator) in [(1, lo, hi), (2, hi, lo)] {
        if scan.pole_heads & bit == 0 {
            continue;
        }
        if small_integer(ctx, denominator)? == Some(0) {
            continue;
        }
        let output = ctx.guarded(
            ctx.multiply(numerator, ctx.power(denominator, minus)?)?,
            &guards,
        )?;
        if verin_checking::checkers::exact_wave_identity(ctx, input, output)? {
            return Ok(Some(Rewrite::new(output, &[])));
        }
    }
    Ok(None)
}

struct Coordinates {
    circular: [FunctionId; 2],
    hyperbolic: Option<[FunctionId; 2]>,
    pair: Option<[FunctionId; 2]>,
    angles: Vec<Expr>,
    poles: Vec<Expr>,
    pole_heads: u8,
}

impl Coordinates {
    fn coordinate(&self, head: FunctionId) -> Option<[FunctionId; 2]> {
        if self.circular.contains(&head) {
            Some(self.circular)
        } else {
            self.hyperbolic.filter(|p| p.contains(&head))
        }
    }

    fn visit(&mut self, ctx: &Ctx<'_>, e: Expr, budget: &mut usize) -> Result<bool, Error> {
        if *budget == 0 {
            return Ok(false);
        }
        *budget -= 1;
        match ctx.view(e)? {
            NodeView::Integer(_) | NodeView::Rational(_) => Ok(true),
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() || function == B::Multiply.id() => {
                for &child in arguments {
                    if !self.visit(ctx, child, budget)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            NodeView::Call {
                function,
                arguments: [base, exponent],
            } if function == B::Power.id() => {
                let Some(n) = small_integer(ctx, *exponent)? else {
                    return Ok(false);
                };
                if n < 0
                    && !self.poles.contains(base)
                    && let NodeView::Call { function, .. } = ctx.view(*base)?
                    && let Some([low, _]) = self.coordinate(function)
                {
                    self.poles.push(*base);
                    self.pole_heads |= if function == low { 1 } else { 2 };
                }
                self.visit(ctx, *base, budget)
            }
            NodeView::Call {
                function,
                arguments: [u],
            } if let Some(pair) = self.coordinate(function) => {
                if self.pair.is_some_and(|old| old != pair) {
                    return Ok(false);
                }
                self.pair = Some(pair);
                if !self.angles.contains(u) {
                    self.angles.push(*u);
                }
                Ok(self.angles.len() <= 4)
            }
            _ => Ok(false),
        }
    }
}
