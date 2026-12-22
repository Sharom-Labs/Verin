//! A guarded zero retains the original domain when its guards are precisely
//! the nonzero tests of the inverted subexpressions, and all other operations
//! are total. In that case no Laurent-polynomial domain factoring is needed.

use verin_arithmetic::{ArithmeticError, Rational};
use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView};
use verin_polynomials::{Monomial, MultivariateRationalPolynomial as Q, PolynomialError};

use super::{
    Coordinates, Gaussian, Input, MAX_DEPTH, MAX_NODES, euler_runtime, finite_symbol, reading,
};

/// `None` means the syntactic domain proof could not be used. Leave it to the
/// general checker, which also handles equivalent but nonidentical guards.
pub(super) fn shortcut(ctx: &Ctx<'_>, input: Expr, output: Expr) -> Result<Option<bool>, Error> {
    let (value, _) = super::split(ctx, output)?;
    if !matches!(ctx.view(value)?, NodeView::Integer(n) if n.is_zero()) {
        return Ok(None);
    }
    let mut bases = Vec::new();
    let mut remaining = MAX_NODES;
    if !denominators(ctx, input, &mut bases, &mut remaining, 0)? {
        return Ok(None);
    }
    let guards = bases
        .into_iter()
        .map(|base| ctx.construct_builtin(B::NotEqual, &[base, value]))
        .collect::<Result<Vec<_>, _>>()?;
    if output != ctx.guarded(value, &guards)? {
        return Ok(None);
    }
    let mut coordinates = Coordinates::new(ctx);
    coordinates.composite_angles = true;
    coordinates.quadratics = Some(Vec::new());
    let Some(left) = coordinates.lower(ctx, Input::Expr(input), 0)? else {
        return Ok(None);
    };
    if !coordinates.waves {
        return Ok(None);
    }
    let width = 3 * (coordinates.symbols.len() + 1);
    let d = Gaussian::from_i64(coordinates.denominator);
    let check = || -> Result<bool, ArithmeticError> {
        let p = euler_runtime::numerator(width, &d, &left, ctx.run())?;
        let relations = coordinates.quadratics.unwrap_or_default();
        Ok(reduces_to_zero(ctx, &p.real, &relations)?
            && reduces_to_zero(ctx, &p.imaginary, &relations)?)
    };
    match check() {
        Ok(answer) => Ok(Some(answer)),
        Err(ArithmeticError::Interrupted(i)) => Err(i.into()),
        Err(_) => Ok(None),
    }
}

fn denominators(
    ctx: &Ctx<'_>,
    e: Expr,
    bases: &mut Vec<Expr>,
    left: &mut usize,
    depth: usize,
) -> Result<bool, Error> {
    if *left == 0 || depth >= MAX_DEPTH {
        return Ok(false);
    }
    *left -= 1;
    match ctx.view(e)? {
        NodeView::Integer(_) | NodeView::Rational(_) => Ok(true),
        NodeView::Symbol(_) => finite_symbol(ctx, e),
        NodeView::Call { arguments: [], .. } => super::phase::is_pi(ctx, e),
        NodeView::Call {
            function,
            arguments,
        } => {
            let args = if function == B::Power.id() {
                let Some(n) = reading::integer_exponent(ctx, arguments)?.filter(|&n| n != 0) else {
                    return Ok(reading::is_imaginary_unit(ctx, arguments)?
                        || quadratic(ctx, arguments)?.is_some());
                };
                let [base, _] = arguments else {
                    return Ok(false);
                };
                if n < 0 && !bases.contains(base) {
                    bases.push(*base);
                }
                std::slice::from_ref(base)
            } else if function == B::Tan.id() {
                let [angle] = arguments else {
                    return Ok(false);
                };
                let cosine = ctx.construct_builtin(B::Cos, &[*angle])?;
                if !bases.contains(&cosine) {
                    bases.push(cosine);
                }
                arguments
            } else if [B::Add, B::Multiply, B::Exp, B::Sin, B::Cos]
                .iter()
                .any(|f| f.id() == function)
            {
                arguments
            } else {
                return Ok(false);
            };
            for &arg in args {
                if !denominators(ctx, arg, bases, left, depth + 1)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

/// Introduce only the relation t²=q, true for the exact principal root of
/// a positive rational q. No branch or algebraic independence is inferred.
pub(super) fn quadratic(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<Option<Rational>, Error> {
    let [base, exponent] = arguments else {
        return Ok(None);
    };
    if !matches!(ctx.view(*exponent)?, NodeView::Rational(q)
        if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2))
    {
        return Ok(None);
    }
    Ok(match ctx.view(*base)? {
        NodeView::Integer(n) if n.to_i64().is_some_and(|n| n > 0) => {
            Some(Rational::from_integer(n.clone()))
        }
        NodeView::Rational(q)
            if q.numerator().to_i64().is_some_and(|n| n > 0)
                && q.denominator().to_i64().is_some() =>
        {
            Some(q.clone())
        }
        _ => None,
    })
}

fn reduces_to_zero(
    ctx: &Ctx<'_>,
    p: &Q,
    relations: &[(usize, Rational)],
) -> Result<bool, ArithmeticError> {
    if relations.is_empty() || p.is_zero() {
        return Ok(p.is_zero());
    }
    let run = ctx.run();
    let terms = p
        .terms()
        .iter()
        .map(|(m, c)| {
            run.check()?;
            let mut exponents = m.exponents().to_vec();
            let mut c = c.clone();
            for (slot, q) in relations {
                let exponent = &mut exponents[3 * *slot];
                let power = *exponent / 2;
                if power > 128 {
                    return Err(PolynomialError::Undecided);
                }
                if power != 0 {
                    c = c.multiply(&q.power(i64::from(power), run)?, run)?;
                    *exponent %= 2;
                }
            }
            Ok((Monomial::new(exponents), c))
        })
        .collect::<Result<Vec<_>, _>>();
    terms
        .and_then(|terms| Q::new(p.variable_count(), p.order(), terms, run))
        .map(|p| p.is_zero())
        .map_err(|e| match e {
            PolynomialError::Interrupted(i) => ArithmeticError::Interrupted(i),
            _ => ArithmeticError::NotDetermined,
        })
}
