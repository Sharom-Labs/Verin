//! Derivatives of the complete beta quotient and incomplete real branch.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, FactBits, Integer};

use super::{Differentiator, complete_gamma, named::Named, parameterized_integrals::member};

pub(super) fn value_conditions(
    ctx: &Ctx<'_>,
    f: Named,
    args: &[Expr],
    out: &mut Vec<Expr>,
) -> Result<(), Error> {
    conditions(ctx, f, args, out, false)
}

fn conditions(
    ctx: &Ctx<'_>,
    f: Named,
    args: &[Expr],
    out: &mut Vec<Expr>,
    derivative: bool,
) -> Result<(), Error> {
    match (f, args) {
        (Named::Beta, &[a, b]) => {
            for z in [a, b] {
                complete_gamma::conditions(ctx, Named::GammaFunction, &[z], out)?;
            }
        }
        (Named::BetaIncomplete | Named::BetaRegularized, &[x, a, b]) => {
            for z in [a, b] {
                if !ctx.facts(z)?.bits.contains(FactBits::POSITIVE) {
                    out.push(member(ctx, z, "PositiveReals")?);
                }
            }
            let zero = ctx.integer(Integer::ZERO)?;
            let one = ctx.integer(Integer::ONE)?;
            out.push(member(ctx, x, "Reals")?);
            if derivative {
                out.push(ctx.construct_builtin(B::Less, &[zero, x])?);
                out.push(ctx.construct_builtin(B::Less, &[x, one])?);
            } else {
                out.push(ctx.construct_builtin(B::LessOrEqual, &[zero, x])?);
                out.push(ctx.construct_builtin(B::LessOrEqual, &[x, one])?);
            }
        }
        _ => unreachable!("beta function arity is checked by its constructor"),
    }
    Ok(())
}

impl Differentiator<'_, '_> {
    pub(super) fn beta(&mut self, f: Named, args: &[Expr]) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let mut guards = Vec::new();
        conditions(ctx, f, args, &mut guards, true)?;
        let minus = ctx.integer(Integer::from_i64(-1))?;
        let subtract = |a, b| ctx.add(a, ctx.multiply(minus, b)?);
        match (f, args) {
            (Named::Beta, &[a, b]) => {
                let s = ctx.add(a, b)?;
                complete_gamma::conditions(ctx, Named::GammaFunction, &[s], &mut guards)?;
                self.definedness.add_conditions(&guards);
                let common = Named::Polygamma.call(ctx, &[s, self.zero])?;
                let mut result = self.zero;
                for (z, theorem) in [
                    (a, "Verin.Rules.derivativeBetaFirst"),
                    (b, "Verin.Rules.derivativeBetaSecond"),
                ] {
                    let dz = self.argument(z)?;
                    if dz != self.zero {
                        let at_z = Named::Polygamma.call(ctx, &[z, self.zero])?;
                        result = ctx.add(result, ctx.multiply(subtract(at_z, common)?, dz)?)?;
                        self.cite(theorem);
                    }
                }
                ctx.multiply(f.call(ctx, args)?, result)
            }
            (Named::BetaIncomplete | Named::BetaRegularized, &[x, a, b]) => {
                if self.mentions(a)? || self.mentions(b)? {
                    return Err(Error::new(
                        ErrorKind::InvalidArgument {
                            parameter: "expression".into(),
                        },
                        "an incomplete beta derivative requires fixed shape parameters",
                    ));
                }
                self.definedness.add_conditions(&guards);
                let dx = self.argument(x)?;
                if dx == self.zero {
                    return Ok(dx);
                }
                let u = ctx.power(x, subtract(a, self.one)?)?;
                let v = ctx.power(subtract(self.one, x)?, subtract(b, self.one)?)?;
                let mut factors = vec![u, v, dx];
                if f == Named::BetaRegularized {
                    factors.push(ctx.power(Named::Beta.call(ctx, &[a, b])?, minus)?);
                    self.cite("Verin.Rules.derivativeBetaIncompleteRegularized");
                } else {
                    self.cite("Verin.Rules.derivativeBetaIncomplete");
                }
                self.multiply(&factors)
            }
            _ => unreachable!("beta function arity is checked by its constructor"),
        }
    }
}
