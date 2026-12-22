//! A residual written in both angle and exponential coordinates can be
//! identically zero without having a cheap-looking rewrite in either
//! coordinate system. Ask the independent Euler checker directly.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView};

use crate::rewrite::{Rewrite, half, integer, relation, small_integer};

#[derive(Default)]
struct Scan {
    exponentials: u32,
    circular: bool,
    poles: Vec<Expr>,
    tangents: Vec<Expr>,
    mixed: bool,
}

pub(super) fn prove(ctx: &Ctx<'_>, input: Expr, mixed: bool) -> Result<Option<Rewrite>, Error> {
    let mut scan = Scan {
        mixed,
        ..Scan::default()
    };
    if !scan.read(ctx, input, &mut 768)? {
        return Ok(None);
    }
    let exponential = scan.exponentials >= 3 || (scan.exponentials >= 2 && scan.circular);
    let half_angle = !scan.tangents.is_empty() && scan.circular;
    if !exponential && !half_angle {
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
    let output = ctx.guarded(zero, &conditions)?;
    Ok(
        verin_checking::checkers::exact_wave_identity(ctx, input, output)?
            .then_some(Rewrite::new(output, &[])),
    )
}

impl Scan {
    fn read(&mut self, ctx: &Ctx<'_>, input: Expr, remaining: &mut usize) -> Result<bool, Error> {
        let Some(left) = remaining.checked_sub(1) else {
            return Ok(false);
        };
        *remaining = left;
        match ctx.view(input)? {
            NodeView::Integer(_) | NodeView::Rational(_) | NodeView::Symbol(_) => Ok(true),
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
                } else {
                    Ok(*exp == half(ctx)?
                        && matches!(
                            ctx.view(*base)?,
                            NodeView::Integer(_) | NodeView::Rational(_)
                        ))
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
            } if self.mixed && function == B::Tan.id() => {
                if !self.tangents.contains(angle) {
                    self.tangents.push(*angle);
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }
}
