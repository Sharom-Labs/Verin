//! Jacobi argument and parameter derivatives on the certified real branch.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, Integer};

use super::{Differentiator, named::Named, parameterized_integrals::member};

pub(super) fn conditions(ctx: &Ctx<'_>, args: &[Expr], out: &mut Vec<Expr>) -> Result<(), Error> {
    let &[x, m] = args else {
        unreachable!("Jacobi arity is checked at construction")
    };
    let zero = ctx.integer(Integer::ZERO)?;
    let one = ctx.integer(Integer::ONE)?;
    for p in [x, m] {
        out.push(member(ctx, p, "Reals")?);
    }
    out.push(ctx.construct_builtin(B::LessOrEqual, &[zero, m])?);
    out.push(ctx.construct_builtin(B::LessOrEqual, &[m, one])?);
    Ok(())
}

/// Where sn, cn, and dn continue to a complex argument `x + iy` at a real
/// `0 ≤ m ≤ 1`: off the zeros of `cn(y|1-m)² + m sn(x|m)² sn(y|1-m)²`, the
/// common denominator of their addition formulas.
pub(super) fn regular_conditions(ctx: &Ctx<'_>, args: &[Expr]) -> Result<Vec<Expr>, Error> {
    let &[z, m] = args else {
        unreachable!("Jacobi arity is checked at construction")
    };
    let part = |name: &str| {
        let function = ctx
            .registry()
            .function(name)
            .ok_or_else(|| Error::new(ErrorKind::Internal, format!("{name} is not registered")))?;
        ctx.construct(function, &[z])
    };
    let (x, y) = (part("real_part")?, part("imaginary_part")?);
    let zero = ctx.integer(Integer::ZERO)?;
    let one = ctx.integer(Integer::ONE)?;
    let two = ctx.integer(Integer::from_i64(2))?;
    let minus = ctx.integer(Integer::from_i64(-1))?;
    let complement = ctx.add(one, ctx.multiply(minus, m)?)?;
    let square = |f: Named, u, p| ctx.power(f.call(ctx, &[u, p])?, two);
    let crossed = ctx.construct_builtin(
        B::Multiply,
        &[
            m,
            square(Named::JacobiSn, x, m)?,
            square(Named::JacobiSn, y, complement)?,
        ],
    )?;
    let denominator = ctx.add(square(Named::JacobiCn, y, complement)?, crossed)?;
    Ok(vec![
        member(ctx, m, "Reals")?,
        ctx.construct_builtin(B::LessOrEqual, &[zero, m])?,
        ctx.construct_builtin(B::LessOrEqual, &[m, one])?,
        ctx.construct_builtin(B::NotEqual, &[denominator, zero])?,
    ])
}

impl Differentiator<'_, '_> {
    pub(super) fn jacobi_elliptic(&mut self, f: Named, args: &[Expr]) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let &[x, m] = args else {
            unreachable!("Jacobi arity is checked at construction")
        };
        let mut guards = Vec::new();
        conditions(ctx, args, &mut guards)?;
        self.definedness.add_conditions(&guards);
        let dx = self.argument(x)?;
        let argument = if dx == self.zero {
            self.zero
        } else {
            let slope = self.jacobi_x_partial(f, args)?;
            ctx.multiply(slope, dx)?
        };
        let dm = self.argument(m)?;
        if dm == self.zero {
            return Ok(argument);
        }
        let partial = self.jacobi_m_partial(f, x, m)?;
        ctx.add(argument, ctx.multiply(dm, partial)?)
    }

    fn jacobi_x_partial(&mut self, f: Named, args: &[Expr]) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let m = args[1];
        let minus = ctx.integer(Integer::from_i64(-1))?;
        let sn = || Named::JacobiSn.call(ctx, args);
        let cn = || Named::JacobiCn.call(ctx, args);
        let dn = || Named::JacobiDn.call(ctx, args);
        let at_one = m == self.one;
        match f {
            Named::JacobiSn => {
                self.cite(if at_one {
                    "Verin.Rules.derivativeJacobiSnAtOne"
                } else {
                    "Verin.Rules.derivativeJacobiSn"
                });
                self.multiply(&[cn()?, dn()?])
            }
            Named::JacobiCn => {
                self.cite(if at_one {
                    "Verin.Rules.derivativeJacobiSechAtOne"
                } else {
                    "Verin.Rules.derivativeJacobiCn"
                });
                self.multiply(&[minus, sn()?, dn()?])
            }
            Named::JacobiDn => {
                self.cite(if at_one {
                    "Verin.Rules.derivativeJacobiSechAtOne"
                } else {
                    "Verin.Rules.derivativeJacobiDn"
                });
                self.multiply(&[minus, m, sn()?, cn()?])
            }
            Named::JacobiAmplitude => {
                self.cite(if at_one {
                    "Verin.Rules.derivativeJacobiAmplitudeAtOne"
                } else {
                    "Verin.Rules.derivativeJacobiAmplitude"
                });
                dn()
            }
            _ => unreachable!("not a Jacobi elliptic function"),
        }
    }

    fn jacobi_m_partial(&mut self, f: Named, x: Expr, m: Expr) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let args = [x, m];
        let sn = Named::JacobiSn.call(ctx, &args)?;
        let cn = Named::JacobiCn.call(ctx, &args)?;
        let dn = Named::JacobiDn.call(ctx, &args)?;
        let amplitude = self.jacobi_amplitude_m_partial(x, m, sn, cn, dn)?;
        let minus = ctx.integer(Integer::from_i64(-1))?;
        let two = ctx.integer(Integer::from_i64(2))?;
        match f {
            Named::JacobiSn => ctx.multiply(cn, amplitude),
            Named::JacobiCn => self.multiply(&[minus, sn, amplitude]),
            Named::JacobiDn => {
                let radicand_slope = ctx.add(
                    ctx.multiply(sn, sn)?,
                    self.multiply(&[two, m, sn, cn, amplitude])?,
                )?;
                let reciprocal = ctx.power(ctx.multiply(two, dn)?, minus)?;
                self.multiply(&[minus, radicand_slope, reciprocal])
            }
            Named::JacobiAmplitude => Ok(amplitude),
            _ => unreachable!("not a Jacobi elliptic function"),
        }
    }

    fn jacobi_amplitude_m_partial(
        &mut self,
        x: Expr,
        m: Expr,
        sn: Expr,
        cn: Expr,
        dn: Expr,
    ) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let minus = ctx.integer(Integer::from_i64(-1))?;
        let twice = ctx.integer(Integer::from_i64(2))?;
        let quarter = ctx.power(ctx.integer(Integer::from_i64(4))?, minus)?;
        let delta = ctx.add(self.one, ctx.multiply(minus, m)?)?;
        let boundary = ctx.multiply(sn, cn)?;
        let x_dn = ctx.multiply(x, dn)?;
        let origin = ctx.multiply(quarter, ctx.add(boundary, ctx.multiply(minus, x)?)?)?;
        let sn_over_dn = ctx.multiply(sn, ctx.power(dn, minus)?)?;
        let unit = ctx.multiply(quarter, ctx.add(x_dn, ctx.multiply(minus, sn_over_dn)?)?)?;
        let phi = Named::JacobiAmplitude.call(ctx, &[x, m])?;
        let e = Named::EllipticSecond.call(ctx, &[phi, m])?;
        // Implicitly differentiate F(am(x|m)|m)=x. At fixed real x,
        // dn is positive; use the removable endpoint partials directly.
        let numerator = ctx.add(
            ctx.add(ctx.multiply(delta, x_dn)?, self.multiply(&[minus, dn, e])?)?,
            ctx.multiply(m, boundary)?,
        )?;
        let denominator = self.multiply(&[twice, m, delta])?;
        let interior = ctx.multiply(numerator, ctx.power(denominator, minus)?)?;
        let zero = ctx.construct_builtin(B::Equal, &[m, self.zero])?;
        let one = ctx.construct_builtin(B::Equal, &[m, self.one])?;
        let always = ctx.construct_builtin(B::True, &[])?;
        ctx.construct_builtin(B::Piecewise, &[origin, zero, unit, one, interior, always])
    }
}
