//! Guarded argument derivatives for the real Lambert branches and disk Lerch series.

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

pub(super) fn conditions(
    ctx: &Ctx<'_>,
    f: Named,
    args: &[Expr],
    out: &mut Vec<Expr>,
) -> Result<(), Error> {
    let z = args[0];
    let zero = ctx.integer(Integer::ZERO)?;
    let one = ctx.integer(Integer::ONE)?;
    if f == Named::Lerch {
        let modulus = ctx.construct_builtin(B::Magnitude, &[z])?;
        out.push(ctx.construct_builtin(B::Less, &[modulus, one])?);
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
        let slope = if f == Named::Lerch {
            let [s, a] = [args[1], args[2]];
            if self.mentions(s)? || self.mentions(a)? {
                return Err(varying(
                    "expression",
                    "the Lerch argument derivative requires fixed s and a",
                ));
            }
            let shifted_a = ctx.add(a, self.one)?;
            let left = f.call(ctx, &[z, ctx.add(s, minus)?, shifted_a])?;
            let right = self.multiply(&[minus, a, f.call(ctx, &[z, s, shifted_a])?])?;
            self.cite("Verin.Rules.derivativeLerchTranscendent");
            ctx.add(left, right)?
        } else {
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
