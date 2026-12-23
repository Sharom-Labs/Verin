//! Read the factorial recurrence from the exact expression structure.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, Integer, NodeView, Rational};
use verin_polynomials::RationalPolynomial as Poly;

use crate::{geometric, int, rational};

pub(super) const MAX_DEGREE: usize = 20;

pub(super) fn integer(n: i64) -> Rational {
    Rational::from_integer(Integer::from_i64(n))
}

pub(super) fn linear(root: &Rational) -> Poly {
    Poly::new(vec![root.negate(), Rational::ONE])
}

pub(super) struct Term {
    pub core: Expr,
    pub poly: Poly,
    pub scale: Rational,
    pub zeros: Vec<Rational>,
    pub poles: Vec<Rational>,
    pub arguments: Vec<(i64, i64)>,
}

impl Term {
    pub(super) fn read(ctx: &Ctx<'_>, body: Expr) -> Result<Option<Self>, Error> {
        let Some(factorial) = ctx.registry().function("factorial") else {
            return Ok(None);
        };
        let NodeView::Lambda { arity: 1, body } = ctx.view(body)? else {
            return Ok(None);
        };
        let parts = factors(ctx, body)?;
        let mut result = Self {
            core: int(ctx, 1)?,
            poly: Poly::constant(Rational::ONE),
            scale: Rational::ONE,
            zeros: Vec::new(),
            poles: Vec::new(),
            arguments: Vec::new(),
        };
        let run = ctx.run();
        for &part in parts {
            ctx.check()?;
            if let Some((argument, exponent)) = factorial_factor(ctx, part, factorial)? {
                let Some((offset, slope)) = geometric::affine(ctx, argument, 0)? else {
                    return Ok(None);
                };
                if slope == 0 || slope.unsigned_abs() > 8 {
                    return Ok(None);
                }
                let powers = if slope > 0 {
                    1..=slope
                } else {
                    (slope + 1)..=0
                };
                for shift in powers {
                    let power = if slope > 0 { exponent } else { -exponent };
                    let root =
                        Rational::from_i128_ratio(-i128::from(offset + shift), i128::from(slope))?;
                    result.scale = result
                        .scale
                        .multiply(&integer(slope).power(power, run)?, run)?;
                    let roots = if power > 0 {
                        &mut result.zeros
                    } else {
                        &mut result.poles
                    };
                    roots.extend(std::iter::repeat_n(root, power.unsigned_abs() as usize));
                    if result.zeros.len() + result.poles.len() > MAX_DEGREE {
                        return Ok(None);
                    }
                }
                result.arguments.push((offset, slope));
                result.core = ctx.multiply(result.core, part)?;
            } else if let Some(poly) = polynomial(ctx, part)? {
                if result.poly.degree().unwrap_or(0) + poly.degree().unwrap_or(0) > MAX_DEGREE {
                    return Ok(None);
                }
                result.poly = result.poly.multiply(&poly, run)?;
            } else if let Some(g) = geometric::term(ctx, part, 0)? {
                result.scale = result.scale.multiply(&g.ratio, run)?;
                result.core = ctx.multiply(result.core, part)?;
            } else {
                return Ok(None);
            }
        }
        Ok((!result.arguments.is_empty()).then_some(result))
    }
}

pub(super) fn factors(ctx: &Ctx<'_>, body: Expr) -> Result<Vec<Expr>, Error> {
    Ok(match ctx.view(body)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Multiply.id() => arguments.to_vec(),
        _ => vec![body],
    })
}

pub(super) fn factorial_factor(
    ctx: &Ctx<'_>,
    factor: Expr,
    factorial: verin_kernel::FunctionId,
) -> Result<Option<(Expr, i64)>, Error> {
    let (base, exponent) = match ctx.view(factor)? {
        NodeView::Call {
            function,
            arguments: [base, exp],
        } if function == B::Power.id() => {
            let NodeView::Integer(exp) = ctx.view(*exp)? else {
                return Ok(None);
            };
            let Some(exp) = exp.to_i64().filter(|p| *p != 0 && p.unsigned_abs() <= 8) else {
                return Ok(None);
            };
            (*base, exp)
        }
        _ => (factor, 1),
    };
    Ok(match ctx.view(base)? {
        NodeView::Call {
            function,
            arguments: [arg],
        } if function == factorial => Some((*arg, exponent)),
        _ => None,
    })
}

pub(super) fn polynomial(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Poly>, Error> {
    ctx.check()?;
    if let Some(q) = rational(ctx, e)? {
        return Ok(Some(Poly::constant(q)));
    }
    let run = ctx.run();
    Ok(Some(match ctx.view(e)? {
        NodeView::Slot(0) => Poly::variable(),
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() || function == B::Multiply.id() => {
            let multiply = function == B::Multiply.id();
            let mut result = Poly::constant(integer(i64::from(multiply)));
            for &part in arguments {
                let Some(p) = polynomial(ctx, part)? else {
                    return Ok(None);
                };
                if multiply && result.degree().unwrap_or(0) + p.degree().unwrap_or(0) > MAX_DEGREE {
                    return Ok(None);
                }
                result = if multiply {
                    result.multiply(&p, run)?
                } else {
                    result.add(&p, run)?
                };
            }
            result
        }
        NodeView::Call {
            function,
            arguments: [base, exp],
        } if function == B::Power.id() => {
            let NodeView::Integer(exp) = ctx.view(*exp)? else {
                return Ok(None);
            };
            let Some(exp) = exp.to_i64().filter(|n| (1..=MAX_DEGREE as i64).contains(n)) else {
                return Ok(None);
            };
            let Some(base) = polynomial(ctx, *base)? else {
                return Ok(None);
            };
            if base.degree().unwrap_or(0) * exp as usize > MAX_DEGREE {
                return Ok(None);
            }
            let mut result = Poly::constant(Rational::ONE);
            for _ in 0..exp {
                result = result.multiply(&base, run)?;
            }
            result
        }
        _ => return Ok(None),
    }))
}
