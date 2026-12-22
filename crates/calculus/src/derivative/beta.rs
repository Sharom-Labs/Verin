//! Derivatives of the complete beta quotient and incomplete real branch.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FactBits, Integer};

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
                let dx = self.argument(x)?;
                let da = self.argument(a)?;
                let db = self.argument(b)?;
                self.definedness.add_conditions(&guards);
                let mut terms = Vec::new();
                if dx != self.zero {
                    let u = ctx.power(x, subtract(a, self.one)?)?;
                    let v = ctx.power(subtract(self.one, x)?, subtract(b, self.one)?)?;
                    let mut factors = vec![u, v, dx];
                    if f == Named::BetaRegularized {
                        factors.push(ctx.power(Named::Beta.call(ctx, &[a, b])?, minus)?);
                        self.cite("Verin.Rules.derivativeBetaIncompleteRegularized");
                    } else {
                        self.cite("Verin.Rules.derivativeBetaIncomplete");
                    }
                    terms.push(self.multiply(&factors)?);
                }
                if da != self.zero || db != self.zero {
                    let incomplete = Named::BetaIncomplete.call(ctx, args)?;
                    let beta = Named::Beta.call(ctx, &[a, b])?;
                    let zero = self.zero;
                    let digamma = |s| Named::Polygamma.call(ctx, &[s, zero]);
                    let common = digamma(ctx.add(a, b)?)?;
                    for (shape, other, derivative, swap) in [(a, b, da, false), (b, a, db, true)] {
                        if derivative == self.zero {
                            continue;
                        }
                        let normalization = subtract(digamma(shape)?, common)?;
                        let partial = if swap {
                            let y = subtract(self.one, x)?;
                            let reflected = Named::BetaIncomplete.call(ctx, &[y, shape, other])?;
                            let tail =
                                self.incomplete_beta_first_partial(y, shape, other, reflected)?;
                            subtract(ctx.multiply(beta, normalization)?, tail)?
                        } else {
                            self.incomplete_beta_first_partial(x, shape, other, incomplete)?
                        };
                        let partial = if f == Named::BetaRegularized {
                            let normalized =
                                subtract(partial, ctx.multiply(incomplete, normalization)?)?;
                            ctx.multiply(normalized, ctx.power(beta, minus)?)?
                        } else {
                            partial
                        };
                        terms.push(ctx.multiply(partial, derivative)?);
                    }
                }
                ctx.construct_builtin(B::Add, &terms)
            }
            _ => unreachable!("beta function arity is checked by its constructor"),
        }
    }

    /// On 0 < x < 1 and positive shapes the Gauss expansion is locally
    /// uniformly convergent. Differentiation in the first shape inserts
    /// log(x) and a second copy of 1/(alpha+k) in each coefficient.
    fn incomplete_beta_first_partial(
        &mut self,
        x: Expr,
        alpha: Expr,
        beta: Expr,
        incomplete: Expr,
    ) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let minus = ctx.integer(Integer::from_i64(-1))?;
        let shifted = ctx.add(alpha, self.one)?;
        let upper = ctx.construct_builtin(
            B::Tuple,
            &[alpha, alpha, ctx.add(self.one, ctx.multiply(minus, beta)?)?],
        )?;
        let lower = ctx.construct_builtin(B::Tuple, &[shifted, shifted])?;
        let series = Named::Hypergeometric.call(ctx, &[x, upper, lower])?;
        let log = ctx.construct_builtin(B::Log, &[x])?;
        let correction = self.multiply(&[
            minus,
            ctx.power(x, alpha)?,
            ctx.power(alpha, ctx.integer(Integer::from_i64(-2))?)?,
            series,
        ])?;
        ctx.add(ctx.multiply(log, incomplete)?, correction)
    }
}
