//! Derivatives of cylindrical functions on their analytic sheets.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, FactBits, Integer, NodeView,
};

use super::{Differentiator, named::Named, parameterized_integrals::member};

pub(super) fn conditions(
    ctx: &Ctx<'_>,
    f: Named,
    args: &[Expr],
    out: &mut Vec<Expr>,
) -> Result<(), Error> {
    let &[x, nu] = args else {
        unreachable!("cylindrical arity is checked by construction")
    };
    if ctx.facts(x)?.bits.contains(FactBits::POSITIVE) {
        return Ok(());
    }
    if matches!(f, Named::SphericalJ | Named::SphericalY)
        && matches!(ctx.view(nu)?, NodeView::Integer(n) if n.signum() >= 0)
    {
        if f == Named::SphericalY {
            out.push(ctx.construct_builtin(B::NotEqual, &[x, ctx.integer(Integer::ZERO)?])?);
        }
        return Ok(());
    }
    let entire_at_integer = matches!(f, Named::BesselJ | Named::BesselI);
    if entire_at_integer && matches!(ctx.view(nu)?, NodeView::Integer(_)) {
        return Ok(());
    }
    let slit = ctx.construct_builtin(B::Not, &[member(ctx, x, "NonpositiveReals")?])?;
    out.push(if entire_at_integer {
        ctx.construct_builtin(B::Or, &[member(ctx, nu, "Integers")?, slit])?
    } else {
        slit
    });
    Ok(())
}

/// Whether the second-kind and Hankel derivative theorems cover order `nu`.
/// Their functions are the connection formulas, which divide by `sin(πν)`
/// (`sin(π(ν + 1/2))` for the spherical one): an integer order, or one not
/// known to avoid them, has the same derivative but no theorem to cite.
pub(crate) fn has_connection_formula(ctx: &Ctx<'_>, f: Named, nu: Expr) -> Result<bool, Error> {
    let spherical = f == Named::SphericalY;
    Ok(match ctx.view(nu)? {
        NodeView::Integer(_) => spherical,
        NodeView::Rational(q) => !spherical || q.denominator().to_i64() != Some(2),
        _ => false,
    })
}

impl Differentiator<'_, '_> {
    pub(super) fn cylindrical(&mut self, f: Named, args: &[Expr]) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let &[x, nu] = args else {
            unreachable!("cylindrical arity is checked by construction")
        };
        let mut guards = Vec::new();
        let order_term = if self.mentions(nu)? {
            let name = f.name();
            // Unlike fixed integer order, a varying order does not remove
            // the argument cut in a whole neighborhood.
            if !ctx.facts(x)?.bits.contains(FactBits::POSITIVE) {
                guards.push(ctx.construct_builtin(B::Not, &[member(ctx, x, "NonpositiveReals")?])?);
            }
            let head = ctx.registry().function(name).ok_or_else(|| {
                Error::new(ErrorKind::Internal, format!("{name} is not registered"))
            })?;
            let partial = verin_sets::derivative_of::build(ctx, ctx.function_value(head)?, 2)?;
            let dnu = self.argument(nu)?;
            self.multiply(&[ctx.apply(partial, args)?, dnu])?
        } else {
            self.zero
        };
        conditions(ctx, f, args, &mut guards)?;
        self.definedness.add_conditions(&guards);
        let dx = self.argument(x)?;
        if dx == self.zero {
            return Ok(order_term);
        }
        let minus = ctx.integer(Integer::from_i64(-1))?;
        let a = f.call(ctx, &[x, ctx.add(nu, minus)?])?;
        let b = f.call(ctx, &[x, ctx.add(nu, self.one)?])?;
        let half = ctx.power(ctx.integer(Integer::from_i64(2))?, minus)?;
        if matches!(f, Named::SphericalJ | Named::SphericalY) {
            // The derivative theorem uses the composition off the principal cut.
            if !ctx.facts(x)?.bits.contains(FactBits::POSITIVE) {
                let slit = ctx.construct_builtin(B::Not, &[member(ctx, x, "NonpositiveReals")?])?;
                self.definedness.add_conditions(&[slit]);
            }
            let difference = ctx.add(a, ctx.multiply(minus, b)?)?;
            let over_x = ctx.multiply(f.call(ctx, args)?, ctx.power(x, minus)?)?;
            let slope = ctx.add(difference, ctx.multiply(minus, over_x)?)?;
            if f == Named::SphericalJ {
                self.cite("Verin.Rules.derivativeSphericalBesselFirstKind");
            } else if has_connection_formula(ctx, f, nu)? {
                self.cite("Verin.Rules.derivativeSphericalBesselSecondKind");
            }
            return ctx.add(self.multiply(&[half, slope, dx])?, order_term);
        }
        let exact_integer = matches!(ctx.view(nu)?, NodeView::Integer(_));
        if !exact_integer
            && matches!(f, Named::BesselJ | Named::BesselI)
            && !ctx.facts(x)?.bits.contains(FactBits::POSITIVE)
        {
            let slit = ctx.construct_builtin(B::Not, &[member(ctx, x, "NonpositiveReals")?])?;
            self.definedness.add_conditions(&[slit]);
        }
        let (slope, theorem) = match f {
            Named::BesselJ => (
                ctx.add(a, ctx.multiply(minus, b)?)?,
                if exact_integer {
                    "Verin.Rules.derivativeBesselFirstKindInteger"
                } else {
                    "Verin.Rules.derivativeBesselFirstKind"
                },
            ),
            Named::BesselY => (
                ctx.add(a, ctx.multiply(minus, b)?)?,
                "Verin.Rules.derivativeBesselSecondKind",
            ),
            Named::HankelFirst | Named::HankelSecond => (
                ctx.add(a, ctx.multiply(minus, b)?)?,
                if f == Named::HankelFirst {
                    "Verin.Rules.derivativeHankelFirstKind"
                } else {
                    "Verin.Rules.derivativeHankelSecondKind"
                },
            ),
            Named::BesselI => (
                ctx.add(a, b)?,
                if exact_integer {
                    "Verin.Rules.derivativeModifiedBesselFirstKindInteger"
                } else {
                    "Verin.Rules.derivativeModifiedBesselFirstKind"
                },
            ),
            Named::BesselK => (
                ctx.multiply(minus, ctx.add(a, b)?)?,
                "Verin.Rules.derivativeModifiedBesselSecondKind",
            ),
            _ => unreachable!("not a cylindrical Bessel function"),
        };
        if matches!(f, Named::BesselJ | Named::BesselI) || has_connection_formula(ctx, f, nu)? {
            self.cite(theorem);
        }
        ctx.add(self.multiply(&[half, slope, dx])?, order_term)
    }
}
