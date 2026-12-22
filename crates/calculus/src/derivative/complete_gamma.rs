//! The complete gamma family has two different singular sets.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, FactBits, Integer};

use super::{Differentiator, named::Named, parameterized_integrals::member};

pub(super) fn conditions(
    ctx: &Ctx<'_>,
    f: Named,
    args: &[Expr],
    out: &mut Vec<Expr>,
) -> Result<(), Error> {
    let z = args[0];
    if !ctx.facts(z)?.bits.contains(FactBits::POSITIVE) {
        let negative_ray = member(ctx, z, "NonpositiveReals")?;
        let excluded = if f == Named::LogGamma {
            negative_ray
        } else {
            ctx.construct_builtin(B::And, &[member(ctx, z, "Integers")?, negative_ray])?
        };
        out.push(ctx.construct_builtin(B::Not, &[excluded])?);
    }
    if let &[_, n] = args {
        out.push(member(ctx, n, "Naturals")?);
    }
    Ok(())
}

impl Differentiator<'_, '_> {
    pub(super) fn complete_gamma(&mut self, f: Named, args: &[Expr]) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let x = args[0];
        let mut guards = Vec::new();
        conditions(ctx, f, args, &mut guards)?;
        self.definedness.add_conditions(&guards);
        let n = if let &[_, n] = args {
            if self.mentions(n)? {
                return Err(Error::new(
                    ErrorKind::InvalidArgument {
                        parameter: "order".into(),
                    },
                    "the polygamma derivative requires a fixed nonnegative integer order",
                ));
            }
            ctx.add(n, ctx.integer(Integer::ONE)?)?
        } else {
            self.zero
        };
        let dx = self.argument(x)?;
        if dx == self.zero {
            return Ok(self.zero);
        }
        let slope = Named::Polygamma.call(ctx, &[x, n])?;
        match f {
            Named::GammaFunction => {
                self.cite("Verin.Rules.derivativeGammaFunction");
                self.multiply(&[f.call(ctx, &[x])?, slope, dx])
            }
            Named::LogGamma => {
                self.cite("Verin.Rules.derivativeLogGamma");
                self.multiply(&[slope, dx])
            }
            Named::Polygamma => {
                self.cite("Verin.Rules.derivativePolygamma");
                self.multiply(&[slope, dx])
            }
            _ => unreachable!(),
        }
    }
}
