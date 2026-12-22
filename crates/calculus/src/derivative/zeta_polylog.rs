//! Chain rules for the polylogarithm and the Hurwitz shift.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, FactBits, Integer};

use super::{Differentiator, named::Named, parameterized_integrals::member};

pub(super) fn conditions(
    ctx: &Ctx<'_>,
    function: Named,
    args: &[Expr],
    out: &mut Vec<Expr>,
) -> Result<(), Error> {
    let one = ctx.integer(Integer::ONE)?;
    if function == Named::Polylog {
        let one_minus_z = ctx.add(
            ctx.multiply(ctx.integer(Integer::from_i64(-1))?, args[0])?,
            one,
        )?;
        if !ctx.facts(one_minus_z)?.bits.contains(FactBits::POSITIVE) {
            let wrong_side = member(ctx, one_minus_z, "NonpositiveReals")?;
            out.push(ctx.construct_builtin(B::Not, &[wrong_side])?);
        }
    } else {
        let from_pole = ctx.add(args[0], ctx.integer(Integer::from_i64(-1))?)?;
        if !ctx
            .facts(from_pole)?
            .bits
            .contains(FactBits::NONZERO | FactBits::POSITIVE | FactBits::NEGATIVE)
        {
            out.push(ctx.construct_builtin(B::NotEqual, &[args[0], one])?);
        }
        if let Some(&a) = args.get(1)
            && !ctx.facts(a)?.bits.contains(FactBits::POSITIVE)
        {
            let real_part = ctx
                .registry()
                .function("real_part")
                .ok_or_else(|| Error::new(ErrorKind::Internal, "real_part is not registered"))?;
            let real = ctx.construct(real_part, &[a])?;
            let zero = ctx.integer(Integer::ZERO)?;
            out.push(ctx.construct_builtin(B::Greater, &[real, zero])?);
        }
    }
    Ok(())
}

impl Differentiator<'_, '_> {
    pub(super) fn zeta_or_polylog(&mut self, f: Named, args: &[Expr]) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let mut guards = Vec::new();
        conditions(ctx, f, args, &mut guards)?;
        self.definedness.add_conditions(&guards);
        let minus_one = ctx.integer(Integer::from_i64(-1))?;
        if f == Named::Polylog {
            let [z, order] = [args[0], args[1]];
            let ds = self.argument(order)?;
            let dz = self.argument(z)?;
            let bits = ctx.facts(z)?.bits;
            if bits.contains(FactBits::ZERO) {
                // Li_s(0) is identically zero in s and has slope one in z.
                self.cite("Verin.Rules.derivativePolylogAtZero");
                return Ok(dz);
            }
            let wrt_order = if ds == self.zero {
                self.zero
            } else {
                let head = ctx
                    .registry()
                    .function("polylog")
                    .ok_or_else(|| Error::new(ErrorKind::Internal, "polylog is not registered"))?;
                let partial = verin_sets::derivative_of::build(ctx, ctx.function_value(head)?, 2)?;
                self.multiply(&[ctx.apply(partial, args)?, ds])?
            };
            if dz == self.zero {
                return Ok(wrt_order);
            }
            let slope = f.call(ctx, &[z, ctx.add(order, minus_one)?])?;
            let nonzero_branch = self.multiply(&[slope, ctx.power(z, minus_one)?, dz])?;
            self.cite("Verin.Rules.derivativePolylog");
            let wrt_argument =
                if bits.contains(FactBits::NONZERO | FactBits::POSITIVE | FactBits::NEGATIVE) {
                    nonzero_branch
                } else {
                    self.cite("Verin.Rules.derivativePolylogAtZero");
                    self.removable(z, dz, nonzero_branch)?
                };
            return ctx.add(wrt_order, wrt_argument);
        }

        let s = args[0];
        let ds = self.argument(s)?;
        // Unlike the shift derivative, the s partial has no rule reducing it
        // to another zeta value. Retain it as the formal partial of this
        // registered function, not of an unrelated undefined symbol.
        let wrt_s = if ds == self.zero {
            self.zero
        } else {
            let head = ctx.registry().function("zeta_function").ok_or_else(|| {
                Error::new(ErrorKind::Internal, "zeta_function is not registered")
            })?;
            let head = verin_sets::derivative_of::build(ctx, ctx.function_value(head)?, 1)?;
            if args.len() == 1 {
                self.cite("Verin.Rules.derivativeRiemannZeta");
            }
            self.multiply(&[ctx.apply(head, args)?, ds])?
        };
        let Some(&a) = args.get(1) else {
            return Ok(wrt_s);
        };
        let da = self.argument(a)?;
        if da == self.zero {
            return Ok(wrt_s);
        }
        let bits = ctx.facts(s)?.bits;
        let zero_branch = ctx.multiply(minus_one, da)?;
        if bits.contains(FactBits::ZERO) {
            self.cite("Verin.Rules.derivativeHurwitzZetaAtZeroOrder");
            return ctx.add(wrt_s, zero_branch);
        }
        let shifted = f.call(ctx, &[ctx.add(s, self.one)?, a])?;
        let nonzero_branch = self.multiply(&[minus_one, s, shifted, da])?;
        self.cite("Verin.Rules.derivativeHurwitzZetaInShift");
        if bits.contains(FactBits::NONZERO | FactBits::POSITIVE | FactBits::NEGATIVE) {
            return ctx.add(wrt_s, nonzero_branch);
        }
        self.cite("Verin.Rules.derivativeHurwitzZetaAtZeroOrder");
        ctx.add(wrt_s, self.removable(s, zero_branch, nonzero_branch)?)
    }

    fn removable(&self, point: Expr, at_zero: Expr, away: Expr) -> Result<Expr, Error> {
        let cond = self.ctx.construct_builtin(B::Equal, &[point, self.zero])?;
        let otherwise = self.ctx.construct_builtin(B::True, &[])?;
        self.ctx
            .construct_builtin(B::Piecewise, &[at_zero, cond, away, otherwise])
    }
}
