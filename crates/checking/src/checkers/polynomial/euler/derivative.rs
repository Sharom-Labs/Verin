//! Decode the source without invoking the differentiator. The candidate
//! uses the ordinary Euler reader, including its disequality guards.
use super::{B, Coordinates, Input, MAX_DEPTH, finite_symbol, reading, split};
use crate::core::derivative::{self, Function, Input as Source, Needs};
use crate::core::gaussian::Gaussian;
use cedar_arithmetic::ArithmeticError;
use cedar_kernel::{Ctx, Error, Expr, FactBits, NodeView};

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
                let slot = match self.symbols.iter().position(|x| *x == e) {
                    Some(i) => i + 1,
                    None => {
                        self.symbols.push(e);
                        self.symbols.len()
                    }
                };
                Ok(Some(Source::Log(slot, Box::new(a))))
            }
            NodeView::Call {
                function,
                arguments: &[arg],
            } => {
                let f = if function == B::Exp.id() {
                    Function::Exp
                } else if function == B::Sin.id() {
                    Function::Sin
                } else if function == B::Cos.id() {
                    Function::Cos
                } else {
                    return Ok(None);
                };
                let Some(x) = self.linear(ctx, arg, depth + 1)? else {
                    return Ok(None);
                };
                Ok(self.propose(&x, 1).then_some(Source::Wave(f, x)))
            }
            _ => Ok(None),
        }
    }

    // Positivity is sufficient, not necessary. Never substitute a mere
    // nonzero fact: the negative real axis is part of the cut.
    fn discharge(&self, ctx: &Ctx<'_>, needs: &Needs) -> Result<bool, Error> {
        match needs {
            Needs::None => Ok(true),
            Needs::Both(a, b) => Ok(self.discharge(ctx, a)? && self.discharge(ctx, b)?),
            Needs::Slit(i, tail) => {
                let Some(&slot) = self.symbols.get(i.wrapping_sub(1)) else {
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
                    && ctx.stored_facts(arg)?.bits.contains(FactBits::POSITIVE)
                    && self.discharge(ctx, tail)?)
            }
        }
    }
}

pub(in crate::checkers) fn exact(
    ctx: &Ctx<'_>,
    source: Expr,
    variable: Expr,
    answer: Expr,
) -> Result<bool, Error> {
    if !matches!(ctx.view(variable)?, NodeView::Symbol(_)) || !finite_symbol(ctx, variable)? {
        return Ok(false);
    }
    let mut c = Coordinates::new(ctx);
    c.symbols.push(variable);
    let (a, ag) = split(ctx, source)?;
    let (b, bg) = split(ctx, answer)?;
    let (Some(input), Some(result)) =
        (c.source(ctx, a, 0)?, c.side(ctx, Input::Expr(b), &bg, &ag)?)
    else {
        return Ok(false);
    };
    match derivative::check(
        3 * (c.symbols.len() + 1),
        &Gaussian::from_i64(c.denominator),
        &input,
        &result,
        ctx.run(),
    ) {
        Ok(Some(needs)) => c.discharge(ctx, &needs),
        Err(ArithmeticError::Interrupted(i)) => Err(i.into()),
        _ => Ok(false),
    }
}
