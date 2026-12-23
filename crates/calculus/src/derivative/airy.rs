//! Derivatives of the two entire series that solve the Airy equation.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, Integer};

use super::{Differentiator, named::Named};

pub(crate) fn slope(ctx: &Ctx<'_>, f: Named, x: Expr) -> Result<Expr, Error> {
    let int = |n| ctx.integer(Integer::from_i64(n));
    let mul = |terms: &[Expr]| ctx.construct_builtin(B::Multiply, terms);
    let minus = int(-1)?;
    let rational = |n, d| ctx.multiply(int(n)?, ctx.power(int(d)?, minus)?);
    let x2 = ctx.power(x, int(2)?)?;
    let x3 = ctx.power(x, int(3)?)?;
    let z = ctx.multiply(x3, rational(1, 9)?)?;
    let empty = ctx.construct_builtin(B::Tuple, &[])?;
    let pfq = |a| {
        let lower = ctx.construct_builtin(B::Tuple, &[a])?;
        Named::Hypergeometric.call(ctx, &[z, empty, lower])
    };
    let coefficient = |n| {
        let a = rational(n, 3)?;
        ctx.power(
            ctx.multiply(
                ctx.power(int(3)?, a)?,
                Named::GammaFunction.call(ctx, &[a])?,
            )?,
            minus,
        )
    };
    let du = mul(&[coefficient(2)?, x2, rational(1, 2)?, pfq(rational(5, 3)?)?])?;
    let dv = ctx.multiply(
        coefficient(1)?,
        ctx.add(
            pfq(rational(4, 3)?)?,
            mul(&[x3, rational(1, 4)?, pfq(rational(7, 3)?)?])?,
        )?,
    )?;
    if f == Named::AiryAi {
        ctx.add(du, ctx.multiply(minus, dv)?)
    } else {
        ctx.multiply(ctx.power(int(3)?, rational(1, 2)?)?, ctx.add(du, dv)?)
    }
}

impl Differentiator<'_, '_> {
    pub(super) fn airy(&mut self, f: Named, x: Expr) -> Result<Expr, Error> {
        let dx = self.argument(x)?;
        if dx == self.zero {
            return Ok(dx);
        }
        self.cite(match f {
            Named::AiryAi => "Verin.Rules.derivativeAiryAi",
            Named::AiryBi => "Verin.Rules.derivativeAiryBi",
            _ => unreachable!(),
        });
        self.ctx.multiply(slope(self.ctx, f, x)?, dx)
    }
}
