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

/// `z` off the cut `[1, ∞)` of the principal continuation. The derivative
/// rule holds on the disk of the series, hence on the whole slit plane.
fn off_cut(ctx: &Ctx<'_>, z: Expr) -> Result<Expr, Error> {
    let minus = ctx.integer(Integer::from_i64(-1))?;
    let w = ctx.add(ctx.integer(Integer::ONE)?, ctx.multiply(minus, z)?)?;
    ctx.construct_builtin(B::Not, &[member(ctx, w, "NonpositiveReals")?])
}

/// The lower parameter `b` is no pole. A series that ends at `degree` has
/// no term with the zero factor of an integer `b ≤ -degree`.
fn pole_guard(
    ctx: &Ctx<'_>,
    b: Expr,
    degree: Option<&Integer>,
    out: &mut Vec<Expr>,
) -> Result<(), Error> {
    if let (Some(degree), Some(poles)) = (degree, termination(ctx, b)?)
        && *degree <= poles
    {
        return Ok(());
    }
    if !ctx.facts(b)?.bits.contains(FactBits::POSITIVE) {
        let integer = member(ctx, b, "Integers")?;
        let nonpositive = member(ctx, b, "NonpositiveReals")?;
        let pole = ctx.construct_builtin(B::And, &[integer, nonpositive])?;
        out.push(ctx.construct_builtin(B::Not, &[pole])?);
    }
    Ok(())
}

/// `n` for the exact parameter `-n ≤ 0`: its rising factorials vanish from
/// index `n + 1` on.
fn termination(ctx: &Ctx<'_>, x: Expr) -> Result<Option<Integer>, Error> {
    Ok(match ctx.view(x)? {
        NodeView::Integer(n) if n.signum() <= 0 => Some(n.negate()),
        _ => None,
    })
}

fn least(a: Option<Integer>, b: Option<Integer>) -> Option<Integer> {
    match (a, b) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (a, b) => a.or(b),
    }
}

/// Where the function is analytic in its arguments: the domain of its
/// values and of its derivatives.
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
            let mut degree = None;
            for &p in a {
                degree = least(degree, termination(ctx, p)?);
            }
            for &p in b {
                pole_guard(ctx, p, degree.as_ref(), out)?;
            }
            if degree.is_none() {
                if a.len() > b.len() + 1 {
                    return Err(invalid(
                        "the defining pFq series is not analytic when p > q+1 unless it terminates",
                    ));
                }
                if a.len() == b.len() + 1 {
                    out.push(off_cut(ctx, z)?);
                }
            }
        }
        (Named::AppellF1, &[x, y, a, upper, c]) => {
            let [b1, b2] = *tuple(ctx, upper)? else {
                return Err(invalid("expected two upper parameters"));
            };
            let (in_a, in_x, in_y) = (
                termination(ctx, a)?,
                termination(ctx, b1)?,
                termination(ctx, b2)?,
            );
            let in_both = in_x.as_ref().zip(in_y.as_ref()).map(|(m, n)| m.add(n));
            pole_guard(ctx, c, least(in_a.clone(), in_both).as_ref(), out)?;
            if in_a.is_none() {
                if in_x.is_none() {
                    out.push(off_cut(ctx, x)?);
                }
                if in_y.is_none() {
                    out.push(off_cut(ctx, y)?);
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
                    let over_c = ctx.power(c, minus)?;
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
