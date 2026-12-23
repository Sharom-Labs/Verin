//! Guarded derivatives for the real Lambert branches and principal Lerch continuation.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, FactBits, Integer, NodeView,
};

use super::{Differentiator, named::Named, parameterized_integrals::member};

fn head(ctx: &Ctx<'_>, name: &str, args: &[Expr]) -> Result<Expr, Error> {
    let function = ctx
        .registry()
        .function(name)
        .ok_or_else(|| Error::new(ErrorKind::Internal, format!("{name} is not registered")))?;
    ctx.construct(function, args)
}

fn branch(ctx: &Ctx<'_>, k: Expr) -> Result<Option<i64>, Error> {
    Ok(match ctx.view(k)? {
        NodeView::Integer(n) => n.to_i64(),
        _ => None,
    })
}

pub(crate) fn conditions(
    ctx: &Ctx<'_>,
    f: Named,
    args: &[Expr],
    out: &mut Vec<Expr>,
) -> Result<(), Error> {
    let z = args[0];
    let zero = ctx.integer(Integer::ZERO)?;
    let one = ctx.integer(Integer::ONE)?;
    if f == Named::Lerch {
        // All three partials continue holomorphically off this cut.
        let re_z = head(ctx, "real_part", &[z])?;
        let im_z = head(ctx, "imaginary_part", &[z])?;
        let left = ctx.construct_builtin(B::Less, &[re_z, one])?;
        let nonreal = ctx.construct_builtin(B::NotEqual, &[im_z, zero])?;
        out.push(ctx.construct_builtin(B::Or, &[left, nonreal])?);
        if !ctx.facts(args[2])?.bits.contains(FactBits::POSITIVE) {
            let re_a = head(ctx, "real_part", &[args[2]])?;
            out.push(ctx.construct_builtin(B::Greater, &[re_a, zero])?);
        }
    } else {
        match branch(ctx, args[1])? {
            Some(0) => (),
            Some(_) => out.push(ctx.construct_builtin(B::NotEqual, &[z, zero])?),
            None => {
                let principal = ctx.construct_builtin(B::Equal, &[args[1], zero])?;
                let nonzero = ctx.construct_builtin(B::NotEqual, &[z, zero])?;
                out.push(ctx.construct_builtin(B::Or, &[principal, nonzero])?);
            }
        }
    }
    Ok(())
}

fn varying(parameter: &'static str, message: &'static str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message,
    )
}

impl Differentiator<'_, '_> {
    pub(super) fn lambert_or_lerch(&mut self, f: Named, args: &[Expr]) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let z = args[0];
        let minus = ctx.integer(Integer::from_i64(-1))?;
        let mut guards = Vec::new();
        conditions(ctx, f, args, &mut guards)?;
        if f == Named::Lerch {
            let [s, a] = [args[1], args[2]];
            let [dz, ds, da] = [self.argument(z)?, self.argument(s)?, self.argument(a)?];
            let mut terms = Vec::with_capacity(3);
            if dz != self.zero {
                // The defining-series identity extends on the principal
                // slit plane, where every shifted Lerch term is analytic.
                let shifted_a = ctx.add(a, self.one)?;
                let left = f.call(ctx, &[z, ctx.add(s, minus)?, shifted_a])?;
                let right = self.multiply(&[minus, a, f.call(ctx, &[z, s, shifted_a])?])?;
                // The catalogue theorem proves the disk rule, not the
                // continuation. Do not cite it for an uncertified disk.
                if ctx.recording() {
                    let modulus = ctx.construct_builtin(B::Magnitude, &[z])?;
                    let gap = ctx.add(self.one, ctx.multiply(minus, modulus)?)?;
                    if ctx.facts(gap)?.bits.contains(FactBits::POSITIVE) {
                        self.cite("Verin.Rules.derivativeLerchTranscendent");
                    }
                }
                terms.push(ctx.multiply(ctx.add(left, right)?, dz)?);
            }
            if ds != self.zero {
                let head = ctx
                    .registry()
                    .function("lerch_transcendent")
                    .ok_or_else(|| {
                        Error::new(ErrorKind::Internal, "lerch_transcendent is not registered")
                    })?;
                let partial = verin_sets::derivative_of::build(ctx, ctx.function_value(head)?, 2)?;
                terms.push(ctx.multiply(ctx.apply(partial, args)?, ds)?);
            }
            if da != self.zero {
                // In the convergent chart the derivative is termwise:
                // ∂a (a+n)^(-s) = -s (a+n)^(-s-1).
                terms.push(self.multiply(&[
                    minus,
                    s,
                    f.call(ctx, &[z, ctx.add(s, self.one)?, a])?,
                    da,
                ])?);
            }
            self.definedness.add_conditions(&guards);
            return ctx.construct_builtin(B::Add, &terms);
        }
        let slope = {
            let k = args[1];
            let Some(real_branch @ (-1 | 0)) = branch(ctx, k)? else {
                return Err(varying(
                    "branch",
                    "the Lambert W derivative currently supports real branch 0 or -1",
                ));
            };
            guards.push(member(ctx, z, "Reals")?);
            let t = ctx.multiply(minus, ctx.power(head(ctx, "E", &[])?, minus)?)?;
            guards.push(ctx.construct_builtin(B::Less, &[t, z])?);
            if real_branch == -1 {
                guards.push(ctx.construct_builtin(B::Less, &[z, self.zero])?);
            }
            let w = f.call(ctx, args)?;
            self.cite("Verin.Rules.derivativeLambertW");
            let exp = ctx.construct_builtin(B::Exp, &[ctx.multiply(minus, w)?])?;
            ctx.multiply(exp, ctx.power(ctx.add(self.one, w)?, minus)?)?
        };
        self.definedness.add_conditions(&guards);
        let dz = self.argument(z)?;
        ctx.multiply(slope, dz)
    }
}
