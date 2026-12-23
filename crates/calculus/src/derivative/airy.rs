//! Derivatives of the two entire series that solve the Airy equation.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, Integer, Rational};

use super::{Differentiator, named::Named, parameterized_integrals::member};

pub(crate) fn slope(ctx: &Ctx<'_>, f: Named, x: Expr) -> Result<Expr, Error> {
    let component = |name| {
        let h = ctx
            .registry()
            .function(name)
            .ok_or_else(|| Error::new(ErrorKind::Internal, format!("{name} is not registered")))?;
        ctx.construct(h, &[x])
    };
    let real = component("real_part")?;
    let positive = ctx.integer(Integer::from_i64(16))?;
    let negative = ctx.integer(Integer::from_i64(-16))?;
    let upper = ctx.construct_builtin(B::GreaterOrEqual, &[real, positive])?;
    let lower = ctx.construct_builtin(B::LessOrEqual, &[real, negative])?;
    let on_real = member(ctx, x, "Reals")?;
    let negative_ray = ctx.construct_builtin(B::And, &[on_real, lower])?;
    let right_sector = if f == Named::AiryAi {
        let imaginary = component("imaginary_part")?;
        let magnitude = ctx.construct_builtin(B::Magnitude, &[imaginary])?;
        let in_sector = ctx.construct_builtin(B::LessOrEqual, &[magnitude, real])?;
        ctx.construct_builtin(B::And, &[upper, in_sector])?
    } else {
        ctx.construct_builtin(B::And, &[on_real, upper])?
    };
    let always = ctx.construct_builtin(B::True, &[])?;
    let never = ctx.construct_builtin(B::False, &[])?;
    let mut branches = Vec::new();
    for (condition, negative) in [(negative_ray, true), (right_sector, false)] {
        if condition == never {
            continue;
        }
        let value = tail_slope(ctx, f, x, negative)?;
        if branches.is_empty() && condition == always {
            return Ok(value);
        }
        branches.extend([value, condition]);
        if condition == always {
            return ctx.construct_builtin(B::Piecewise, &branches);
        }
    }
    let entire = entire_slope(ctx, f, x)?;
    if branches.is_empty() {
        return Ok(entire);
    }
    branches.extend([entire, always]);
    ctx.construct_builtin(B::Piecewise, &branches)
}

fn tail_slope(ctx: &Ctx<'_>, f: Named, x: Expr, negative: bool) -> Result<Expr, Error> {
    let q = |n, d| ctx.rational(Rational::from_i128_ratio(n, d)?);
    let minus = ctx.integer(Integer::from_i64(-1))?;
    let root = ctx.power(ctx.integer(Integer::from_i64(3))?, q(1, 2)?)?;
    let inv_root = ctx.power(root, minus)?;
    let order = q(2, 3)?;
    let point = if negative { ctx.multiply(minus, x)? } else { x };
    let z = ctx.multiply(order, ctx.power(point, q(3, 2)?)?)?;
    if negative {
        let j = Named::BesselJ.call(ctx, &[z, order])?;
        let y = Named::BesselY.call(ctx, &[z, order])?;
        let combination = if f == Named::AiryAi {
            ctx.add(j, ctx.multiply(inv_root, y)?)?
        } else {
            ctx.add(ctx.multiply(inv_root, j)?, ctx.multiply(minus, y)?)?
        };
        return ctx.multiply(ctx.multiply(point, q(1, 2)?)?, combination);
    }
    let pi = ctx.registry().function("pi").expect("registered pi");
    let inv_pi = ctx.power(ctx.construct(pi, &[])?, minus)?;
    let k = Named::BesselK.call(ctx, &[z, order])?;
    let k_over_pi = ctx.multiply(k, inv_pi)?;
    if f == Named::AiryAi {
        let scale = ctx.multiply(ctx.multiply(minus, point)?, inv_root)?;
        ctx.multiply(scale, k_over_pi)
    } else {
        // I_{-2/3}=I_{2/3}+sqrt(3) K_{2/3}/π. Both tails are positive.
        let i = Named::BesselI.call(ctx, &[z, order])?;
        let scaled = ctx.multiply(ctx.multiply(q(2, 1)?, inv_root)?, i)?;
        ctx.multiply(point, ctx.add(scaled, k_over_pi)?)
    }
}

fn entire_slope(ctx: &Ctx<'_>, f: Named, x: Expr) -> Result<Expr, Error> {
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
