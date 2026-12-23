//! A residual mixing different coordinates can vanish without a cheap local
//! rewrite. Propose a guarded zero and let the exact checker verify both the
//! value and its domain.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, NodeView};

use crate::methods::Tools;
use crate::rewrite::{Rewrite, half, integer, relation, small_integer};

#[derive(Default)]
struct Scan {
    exponentials: u32,
    circular: bool,
    radicals: bool,
    composite_power: bool,
    other_fractional_power: bool,
    symbolic: bool,
    poles: Vec<Expr>,
    tangents: Vec<Expr>,
}

pub(super) fn prove(tools: &mut Tools<'_, '_>, input: Expr) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let mut scan = Scan::default();
    if !scan.read(ctx, input, &mut 768)? {
        return Ok(None);
    }
    if !scan.symbolic
        && scan.exponentials == 0
        && scan.poles.is_empty()
        && (scan.composite_power || scan.circular || !scan.tangents.is_empty())
        && verin_checking::checkers::exact_algebraic_zero(ctx, input)?
    {
        return Ok(Some(Rewrite::new(integer(ctx, 0)?, &[])));
    }
    if scan.other_fractional_power {
        return Ok(None);
    }
    let exponential = scan.exponentials >= 3 || (scan.exponentials >= 2 && scan.circular);
    let half_angle = !scan.tangents.is_empty() && scan.circular;
    let wave = exponential || half_angle;
    let radical = scan.radicals && !scan.poles.is_empty();
    if !wave && !radical {
        return Ok(None);
    }
    for angle in scan.tangents {
        let pole = ctx.construct_builtin(B::Cos, &[angle])?;
        if !scan.poles.contains(&pole) {
            scan.poles.push(pole);
        }
    }
    let zero = integer(ctx, 0)?;
    let conditions = scan
        .poles
        .into_iter()
        .map(|base| relation(ctx, B::NotEqual, base, zero))
        .collect::<Result<Vec<_>, _>>()?;
    let output = match ctx.guarded(zero, &conditions) {
        Ok(output) => output,
        Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => return Ok(None),
        Err(error) => return Err(error),
    };
    if wave && verin_checking::checkers::exact_wave_identity(ctx, input, output)? {
        return Ok(Some(Rewrite::new(output, &[])));
    }
    if radical
        && let Some(proposal) = tools.best(input, vec![Rewrite::new(output, &[])])?
        && verin_checking::checkers::exact_simplification(ctx, input, output)?
    {
        return Ok(Some(proposal));
    }
    Ok(None)
}

impl Scan {
    fn read(&mut self, ctx: &Ctx<'_>, input: Expr, remaining: &mut usize) -> Result<bool, Error> {
        let Some(left) = remaining.checked_sub(1) else {
            return Ok(false);
        };
        *remaining = left;
        match ctx.view(input)? {
            NodeView::Integer(_) | NodeView::Rational(_) => Ok(true),
            NodeView::Symbol(_) => {
                self.symbolic = true;
                Ok(true)
            }
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() || function == B::Multiply.id() => {
                for &part in arguments {
                    if !self.read(ctx, part, remaining)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            NodeView::Call {
                function,
                arguments: [base, exp],
            } if function == B::Power.id() => {
                if let Some(n) = small_integer(ctx, *exp)? {
                    if n < 0 && !self.poles.contains(base) {
                        self.poles.push(*base);
                    }
                    self.read(ctx, *base, remaining)
                } else if matches!(ctx.view(*exp)?, NodeView::Rational(q) if q.signum() > 0) {
                    let nested = !matches!(
                        ctx.view(*base)?,
                        NodeView::Integer(_) | NodeView::Rational(_)
                    );
                    let square_root = *exp == half(ctx)?;
                    self.radicals |= nested && square_root;
                    self.composite_power |= nested;
                    self.other_fractional_power |= !square_root;
                    self.read(ctx, *base, remaining)
                } else {
                    Ok(false)
                }
            }
            NodeView::Call {
                function,
                arguments: [_],
            } if function == B::Exp.id() => {
                self.exponentials += 1;
                Ok(true)
            }
            NodeView::Call {
                function,
                arguments: [_],
            } if function == B::Sin.id() || function == B::Cos.id() => {
                self.circular = true;
                Ok(true)
            }
            NodeView::Call {
                function,
                arguments: [angle],
            } if function == B::Tan.id() => {
                if !self.tangents.contains(angle) {
                    self.tangents.push(*angle);
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }
}
