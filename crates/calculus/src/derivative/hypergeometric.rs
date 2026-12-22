//! Derivatives of the defining hypergeometric series, with fixed parameters.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, FactBits, Integer, NodeView,
};

use super::{Differentiator, named::Named, parameterized_integrals::member};

fn tuple<'w>(ctx: &Ctx<'w>, value: Expr) -> Result<&'w [Expr], Error> {
    match ctx.view(value)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Tuple.id() => Ok(arguments),
        _ => Err(invalid("expected a tuple of hypergeometric parameters")),
    }
}

fn invalid(message: &'static str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "expression".into(),
        },
        message,
    )
}

fn disk(ctx: &Ctx<'_>, z: Expr) -> Result<Expr, Error> {
    let norm = ctx.construct_builtin(B::Magnitude, &[z])?;
    ctx.construct_builtin(B::Less, &[norm, ctx.integer(Integer::ONE)?])
}

fn pole_guard(ctx: &Ctx<'_>, b: Expr, out: &mut Vec<Expr>) -> Result<(), Error> {
    if !ctx.facts(b)?.bits.contains(FactBits::POSITIVE) {
        let integer = member(ctx, b, "Integers")?;
        let nonpositive = member(ctx, b, "NonpositiveReals")?;
        let pole = ctx.construct_builtin(B::And, &[integer, nonpositive])?;
        out.push(ctx.construct_builtin(B::Not, &[pole])?);
    }
    Ok(())
}

fn terminates(ctx: &Ctx<'_>, x: Expr) -> Result<bool, Error> {
    Ok(matches!(ctx.view(x)?, NodeView::Integer(n) if n.signum() <= 0))
}

pub(super) fn conditions(
    ctx: &Ctx<'_>,
    f: Named,
    args: &[Expr],
    out: &mut Vec<Expr>,
) -> Result<(), Error> {
    match (f, args) {
        (Named::Hypergeometric, &[z, upper, lower]) => {
            let a = tuple(ctx, upper)?;
            let b = tuple(ctx, lower)?;
            for &p in b {
                pole_guard(ctx, p, out)?;
            }
            let mut polynomial = false;
            for &p in a {
                polynomial |= terminates(ctx, p)?;
            }
            if !polynomial {
                if a.len() > b.len() + 1 {
                    return Err(invalid(
                        "the defining pFq series is not analytic when p > q+1 unless it terminates",
                    ));
                }
                if a.len() == b.len() + 1 {
                    out.push(disk(ctx, z)?);
                }
            }
        }
        (Named::AppellF1, &[x, y, a, upper, c]) => {
            let [b1, b2] = *tuple(ctx, upper)? else {
                return Err(invalid("expected two upper parameters"));
            };
            pole_guard(ctx, c, out)?;
            if !terminates(ctx, a)? {
                if !terminates(ctx, b1)? {
                    out.push(disk(ctx, x)?);
                }
                if !terminates(ctx, b2)? {
                    out.push(disk(ctx, y)?);
                }
            }
        }
        _ => unreachable!("the function constructor checks the arity"),
    }
    Ok(())
}

impl Differentiator<'_, '_> {
    pub(super) fn hypergeometric(&mut self, f: Named, args: &[Expr]) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let variables = if f == Named::Hypergeometric { 1 } else { 2 };
        for &parameter in &args[variables..] {
            if self.mentions(parameter)? {
                return Err(invalid(
                    "a hypergeometric derivative requires fixed upper and lower parameters",
                ));
            }
        }
        let mut guards = Vec::new();
        conditions(ctx, f, args, &mut guards)?;
        self.definedness.add_conditions(&guards);
        let minus = ctx.integer(Integer::from_i64(-1))?;
        let one = self.one;
        let inc = |x| ctx.add(x, one);
        match (f, args) {
            (Named::Hypergeometric, &[z, upper, lower]) => {
                let dz = self.argument(z)?;
                let a = tuple(ctx, upper)?;
                let b = tuple(ctx, lower)?;
                let shift = |parameters: &[Expr]| -> Result<Expr, Error> {
                    let shifted = parameters
                        .iter()
                        .copied()
                        .map(inc)
                        .collect::<Result<Vec<_>, _>>()?;
                    ctx.construct_builtin(B::Tuple, &shifted)
                };
                let x = self.multiply(a)?;
                if x == self.zero || dz == self.zero {
                    return Ok(self.zero);
                }
                let y = ctx.power(self.multiply(b)?, minus)?;
                let shifted = f.call(ctx, &[z, shift(a)?, shift(b)?])?;
                self.cite("Verin.Rules.derivativeHypergeometric");
                self.multiply(&[x, y, shifted, dz])
            }
            (Named::AppellF1, &[x, y, a, upper, c]) => {
                let [b1, b2] = *tuple(ctx, upper)? else {
                    return Err(invalid("expected two upper parameters"));
                };
                let da = inc(a)?;
                let dc = inc(c)?;
                let over_c = ctx.power(c, minus)?;
                let mut sum = self.zero;
                for (i, (z, b)) in [(x, b1), (y, b2)].into_iter().enumerate() {
                    let dz = self.argument(z)?;
                    if dz == self.zero || a == self.zero || b == self.zero {
                        continue;
                    }
                    let pair = if i == 0 {
                        [inc(b1)?, b2]
                    } else {
                        [b1, inc(b2)?]
                    };
                    let upper = ctx.construct_builtin(B::Tuple, &pair)?;
                    let shifted = f.call(ctx, &[x, y, da, upper, dc])?;
                    let term = self.multiply(&[a, b, over_c, shifted, dz])?;
                    sum = ctx.add(sum, term)?;
                    self.cite(if i == 0 {
                        "Verin.Rules.derivativeAppellF1First"
                    } else {
                        "Verin.Rules.derivativeAppellF1Second"
                    });
                }
                Ok(sum)
            }
            _ => unreachable!("the function constructor checks the arity"),
        }
    }
}
