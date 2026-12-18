//! Closed terms are derived only from recognized complete germs, never
//! inferred by extrapolating a finite list of coefficients.

use cedar_kernel::{
    BuiltinFunction as B, Construction, Ctx, Decorations, Error, ErrorKind, Expr,
    FunctionDescriptor, FunctionProperties, Integer, NodeView, Rational, RegistrationError,
    RegistryBuilder, RuleOutcome, SymbolOptions,
};

use super::point::{Place, Point, Side};

const FACTORIAL: &str = "factorial";

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.function(FunctionDescriptor {
        name: FACTORIAL.to_owned(),
        arity: Some(1),
        decorations: Decorations::default(),
        properties: FunctionProperties::default(),
        construct: Some(factorial),
        facts: None,
    })?;
    Ok(())
}

fn factorial(rule: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = rule.ctx();
    let [e] = rule.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let NodeView::Integer(n) = ctx.view(*e)? else {
        return Ok(RuleOutcome::Keep);
    };
    if n.is_negative() {
        return Err(Error::new(
            ErrorKind::Undefined { condition: None },
            "factorial needs a nonnegative integer",
        ));
    }
    let Some(n) = n.to_i64().filter(|&n| n <= 10_000) else {
        return Ok(RuleOutcome::Keep);
    };
    fn product(ctx: &Ctx<'_>, from: i64, to: i64) -> Result<Integer, Error> {
        if from > to {
            return Ok(Integer::ONE);
        }
        if from == to {
            return Ok(Integer::from_i64(from));
        }
        let middle = (from + to) / 2;
        Ok(product(ctx, from, middle)?.multiply(&product(ctx, middle + 1, to)?, ctx.run())?)
    }
    let value = product(ctx, 2, n)?;
    if value.bit_length() > 10_000 {
        return Ok(RuleOutcome::Keep);
    }
    Ok(RuleOutcome::Replace(ctx.integer(value)?))
}

/// An elementary, rational-affine coordinate `intercept + slope*x`.
/// Deliberately declines parameters, other functions and nonlinear products.
fn affine(ctx: &Ctx<'_>, e: Expr, x: Expr) -> Result<Option<(Rational, Rational)>, Error> {
    let zero = || Rational::from_integer(Integer::ZERO);
    let one = || Rational::from_integer(Integer::ONE);
    if e == x {
        return Ok(Some((zero(), one())));
    }
    let run = ctx.run();
    Ok(match ctx.view(e)? {
        NodeView::Integer(n) => Some((Rational::from_integer(n.clone()), zero())),
        NodeView::Rational(q) => Some((q.clone(), zero())),
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() || function == B::Multiply.id() => {
            let add = function == B::Add.id();
            let (mut a, mut b) = (if add { zero() } else { one() }, zero());
            for &argument in arguments {
                let Some((c, d)) = affine(ctx, argument, x)? else {
                    return Ok(None);
                };
                if add {
                    (a, b) = (a.add(&c, run)?, b.add(&d, run)?);
                } else if b.is_zero() || d.is_zero() {
                    (a, b) = (
                        a.multiply(&c, run)?,
                        a.multiply(&d, run)?.add(&b.multiply(&c, run)?, run)?,
                    );
                } else {
                    return Ok(None);
                }
            }
            Some((a, b))
        }
        _ => None,
    })
}

pub(super) fn formula(ctx: &Ctx<'_>, source: Expr, place: Place) -> Result<Option<Expr>, Error> {
    let Point::Finite(at) = place.point else {
        return Ok(None);
    };
    let Some((at, _)) = affine(ctx, at, place.variable)?.filter(|(_, b)| b.is_zero()) else {
        return Ok(None);
    };
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(source)?
    else {
        return Ok(None);
    };
    let (argument, reciprocal) = match arguments {
        [argument]
            if function == B::Exp.id() || function == B::Sin.id() || function == B::Cos.id() =>
        {
            (*argument, false)
        }
        [argument, exponent]
            if function == B::Power.id()
                && matches!(ctx.view(*exponent)?, NodeView::Integer(n) if n.to_i64() == Some(-1)) =>
        {
            (*argument, true)
        }
        _ => return Ok(None),
    };
    let Some((a, b)) = affine(ctx, argument, place.variable)? else {
        return Ok(None);
    };
    let run = ctx.run();
    let center = a.add(&b.multiply(&at, run)?, run)?;
    let slope = if place.side == Side::Left {
        b.negate()
    } else {
        b
    };
    if (reciprocal && center.is_zero()) || slope.is_zero() {
        return Ok(None);
    }
    let Some(naturals) = ctx.registry().function("Naturals") else {
        return Ok(None);
    };
    let n = ctx.fresh_symbol(
        0,
        SymbolOptions {
            domain: Some(ctx.construct(naturals, &[])?),
            ..Default::default()
        },
    )?;
    let one = ctx.integer(Integer::ONE)?;
    let negative_one = ctx.integer(Integer::from_i64(-1))?;
    let t = place.basis(ctx)?;
    if reciprocal {
        // 1/(c + d·t) = Σ ((-d/c)·t)^n / c, for |d·t/c| < 1.
        let ratio = ctx.rational(slope.negate().divide(&center, run)?)?;
        let c = ctx.rational(center)?;
        return Ok(Some(ctx.multiply(
            ctx.power(ctx.multiply(ratio, t)?, n)?,
            ctx.power(c, negative_one)?,
        )?));
    }
    let Some(factorial) = ctx.registry().function(FACTORIAL) else {
        return Ok(None);
    };
    let (index, multiplier) = if function == B::Exp.id() {
        (n, ctx.construct(function, &[ctx.rational(center)?])?)
    } else if center.is_zero() {
        let twice = ctx.multiply(ctx.integer(Integer::from_i64(2))?, n)?;
        (
            if function == B::Sin.id() {
                ctx.add(twice, one)?
            } else {
                twice
            },
            ctx.power(negative_one, n)?,
        )
    } else {
        // D^n f(u) = f(u + n·π/2) for sine and cosine.
        let Some(pi) = ctx.registry().function("pi") else {
            return Ok(None);
        };
        let half = ctx.rational(Rational::new(Integer::ONE, Integer::from_i64(2), run)?)?;
        let shift = ctx.multiply(ctx.multiply(half, ctx.construct(pi, &[])?)?, n)?;
        (
            n,
            ctx.construct(function, &[ctx.add(ctx.rational(center)?, shift)?])?,
        )
    };
    let numerator = ctx.multiply(
        multiplier,
        ctx.power(ctx.multiply(ctx.rational(slope)?, t)?, index)?,
    )?;
    let denominator = ctx.construct(factorial, &[index])?;
    Ok(Some(ctx.multiply(
        numerator,
        ctx.power(denominator, negative_one)?,
    )?))
}
