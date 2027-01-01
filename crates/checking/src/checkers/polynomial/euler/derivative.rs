//! Decode the source without invoking the differentiator. The candidate
//! uses the ordinary Euler reader, including its disequality guards.
use super::{B, Coordinates, Input, MAX_DEPTH, Slot, finite_symbol, reading, split};
use crate::core::derivative::{self, Input as Source, Needs, Oscillation};
use crate::core::gaussian::Gaussian;
use verin_arithmetic::ArithmeticError;
use verin_kernel::{Ctx, Error, Expr, FactBits, NodeView, StandardDomain};

impl Coordinates {
    fn source(&mut self, ctx: &Ctx<'_>, e: Expr, depth: usize) -> Result<Option<Source>, Error> {
        if !self.visit(depth) {
            return Ok(None);
        }
        let input = Input::Expr(e);
        if let Some(q) = Self::literal(ctx, input)? {
            return Ok(Some(Source::Constant(q)));
        }
        match ctx.view(e)? {
            NodeView::Symbol(_) => Ok(self.symbol(ctx, input)?.map(Source::Symbol)),
            NodeView::Call {
                function,
                arguments,
            } if function == B::Power.id() => {
                let Some(n) = reading::integer_exponent(ctx, arguments)? else {
                    return Ok(None);
                };
                let Some(a) = self.source(ctx, arguments[0], depth + 1)? else {
                    return Ok(None);
                };
                Ok(Some(if n < 0 {
                    let denom = if n == -1 {
                        a
                    } else {
                        Source::Power(Box::new(a), -n)
                    };
                    Source::Quotient(Box::new(Source::Constant(Gaussian::ONE)), Box::new(denom))
                } else {
                    Source::Power(Box::new(a), n)
                }))
            }
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() || function == B::Multiply.id() => {
                if depth + arguments.len() > MAX_DEPTH {
                    return Ok(None);
                }
                let mut out = None;
                for &arg in arguments {
                    let Some(a) = self.source(ctx, arg, depth + arguments.len())? else {
                        return Ok(None);
                    };
                    out = Some(match out {
                        None => a,
                        Some(b) if function == B::Add.id() => Source::Add(Box::new(b), Box::new(a)),
                        Some(b) => Source::Product(Box::new(b), Box::new(a)),
                    });
                }
                Ok(out)
            }
            NodeView::Call {
                function,
                arguments: &[arg],
            } if function == B::Log.id() => {
                let Some(a) = self.source(ctx, arg, depth + 1)? else {
                    return Ok(None);
                };
                let slot = self.slot(Slot::Expression(e));
                Ok(Some(Source::Log(slot, Box::new(a))))
            }
            NodeView::Call {
                function,
                arguments: &[arg],
            } => {
                let f = if function == B::Exp.id() {
                    Oscillation::Exp
                } else if function == B::Sin.id() {
                    Oscillation::Sin
                } else if function == B::Cos.id() {
                    Oscillation::Cos
                } else {
                    return Ok(None);
                };
                if let Some(x) = self.linear(ctx, arg, depth + 1, false)? {
                    return Ok(self.propose(&x, 1).then_some(Source::Wave(f, x)));
                }
                let Some(a) = self.source(ctx, arg, depth + 1)? else {
                    return Ok(None);
                };
                Ok(Some(Source::Chain(
                    f,
                    self.slot(Slot::Expression(arg)),
                    Box::new(a),
                )))
            }
            _ => Ok(None),
        }
    }

    // Positivity is sufficient, not necessary. Never substitute a mere
    // nonzero fact: the negative real axis is part of the cut.
    fn discharge(&self, ctx: &Ctx<'_>, guards: &[Expr], needs: &Needs) -> Result<bool, Error> {
        match needs {
            Needs::None => Ok(true),
            Needs::Both(a, b) => {
                Ok(self.discharge(ctx, guards, a)? && self.discharge(ctx, guards, b)?)
            }
            Needs::Slit(i, tail) => {
                let Some(&Slot::Expression(slot)) = self.symbols.get(i.wrapping_sub(1)) else {
                    return Ok(false);
                };
                let NodeView::Call {
                    function,
                    arguments: &[arg],
                } = ctx.view(slot)?
                else {
                    return Ok(false);
                };
                Ok(function == B::Log.id()
                    && off_cut(ctx, arg, guards)?
                    && self.discharge(ctx, guards, tail)?)
            }
        }
    }
}

fn slit_guard(ctx: &Ctx<'_>, u: Expr, g: Expr) -> Result<bool, Error> {
    if let NodeView::Call {
        function,
        arguments: &[member],
    } = ctx.view(g)?
        && function == B::Not.id()
        && let NodeView::Call {
            function,
            arguments: &[arg, set],
        } = ctx.view(member)?
        && function == B::Element.id()
        && arg == u
        && let NodeView::Call {
            function,
            arguments: &[],
        } = ctx.view(set)?
        && Some(function) == ctx.registry().function("NonpositiveReals")
    {
        return Ok(true);
    }
    Ok(false)
}

// Only source assumptions may discharge a slit. An extra condition on
// the answer could remove points where the derivative really exists.
fn off_cut(ctx: &Ctx<'_>, u: Expr, guards: &[Expr]) -> Result<bool, Error> {
    if ctx.stored_facts(u)?.bits.contains(FactBits::POSITIVE) {
        return Ok(true);
    }
    for &g in guards {
        if slit_guard(ctx, u, g)? {
            return Ok(true);
        }
        if let NodeView::Call {
            function,
            arguments: &[l, r],
        } = ctx.view(g)?
        {
            let z = if function == B::Greater.id() && l == u {
                r
            } else if function == B::Less.id() && r == u {
                l
            } else {
                continue;
            };
            if matches!(ctx.view(z)?, NodeView::Integer(n) if n.to_i64() == Some(0)) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

pub(in crate::checkers) enum Claim {
    Derivative,
    Primitive,
}

pub(in crate::checkers) fn exact(
    claim: Claim,
    ctx: &Ctx<'_>,
    source: Expr,
    variable: Expr,
    answer: Expr,
) -> Result<bool, Error> {
    exact_within(claim, ctx, source, variable, answer, None)
}

/// [`exact`], or no proof if a [`Claim::Primitive`] is estimated to take more
/// products of terms than `most_work`.
pub(in crate::checkers) fn exact_within(
    claim: Claim,
    ctx: &Ctx<'_>,
    source: Expr,
    variable: Expr,
    answer: Expr,
    most_work: Option<f64>,
) -> Result<bool, Error> {
    if !matches!(ctx.view(variable)?, NodeView::Symbol(_)) || !finite_symbol(ctx, variable)? {
        return Ok(false);
    }
    let mut c = Coordinates::new(ctx);
    c.symbols.push(Slot::Expression(variable));
    let (a, ag) = split(ctx, source)?;
    let (b, bg) = split(ctx, answer)?;
    let Some(input) = c.source(ctx, a, 0)? else {
        return Ok(false);
    };
    // For the direct complex logarithm, differentiability itself excludes
    // the cut (direct_log_sound). Not for a composite or a real path.
    let direct = matches!(claim, Claim::Derivative)
        && matches!(&input, Source::Log(_, u) if matches!(**u, Source::Symbol(1)))
        && !ctx
            .facts(variable)?
            .domain
            .standard
            .contains(StandardDomain::REALS);
    let mut given = ag;
    if direct {
        for &guard in &bg {
            if slit_guard(ctx, variable, guard)? {
                given.push(guard);
            }
        }
    }
    let Some(result) = c.side(ctx, Input::Expr(b), &bg, &given)? else {
        return Ok(false);
    };
    let width = 3 * (c.symbols.len() + 1);
    let d = Gaussian::from_i64(c.denominator);
    let verdict = match claim {
        Claim::Derivative => derivative::check(width, &d, &input, result, ctx.run()),
        Claim::Primitive => {
            if let Some(most) = most_work {
                let mut work = super::work::Work::new(c.symbols.len());
                work.compare(&input, &result);
                if work.total > most {
                    return Ok(false);
                }
            }
            derivative::primitive(width, &d, &input, &result, ctx.run())
        }
    };
    match verdict {
        Ok(Some(Needs::Slit(i, tail))) if direct => {
            Ok(matches!(&input, Source::Log(j, _) if i == *j) && matches!(*tail, Needs::None))
        }
        Ok(Some(needs)) => c.discharge(ctx, &given, &needs),
        Err(ArithmeticError::Interrupted(i)) => Err(i.into()),
        _ => Ok(false),
    }
}

/// Prepare one partial without using the engine's derivative. The matrix
/// reader supplies the original, unguarded entries. Cut obligations are
/// checked in the extracted traversal, not by the adapter.
pub(in crate::checkers) fn partial(
    ctx: &Ctx<'_>,
    source: Expr,
    variable: Expr,
    answer: Expr,
) -> Result<Option<derivative::Partial>, Error> {
    if !matches!(ctx.view(variable)?, NodeView::Symbol(_)) || !finite_symbol(ctx, variable)? {
        return Ok(None);
    }
    let mut c = Coordinates::new(ctx);
    c.symbols.push(Slot::Expression(variable));
    let Some(source) = c.source(ctx, source, 0)? else {
        return Ok(None);
    };
    let Some(answer) = c.side(ctx, Input::Expr(answer), &[], &[])? else {
        return Ok(None);
    };
    Ok(Some(derivative::Partial {
        width: 3 * (c.symbols.len() + 1),
        scale: Gaussian::from_i64(c.denominator),
        source,
        answer,
    }))
}
