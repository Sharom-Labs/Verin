//! Normalize sums of factored rational terms for products, retaining the
//! original denominator. For example a unit minus a reciprocal square has
//! a quadratic numerator after collecting over its common denominator.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView, Rational};
use verin_polynomials::RationalPolynomial as Poly;

use super::Factors;

pub(super) fn read(ctx: &Ctx<'_>, body: Expr) -> Result<Option<Factors>, Error> {
    let add = match ctx.view(body)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() => Some(arguments),
        _ => None,
    };
    let Some(add) = add else {
        let Some(mut factors) = Factors::read(ctx, body)? else {
            return Ok(None);
        };
        // A quadratic numerator may also have been written expanded.
        for (p, degree) in std::mem::take(&mut factors.numerator) {
            if degree != 2 || !factors.quadratic(ctx, p, 1)? {
                return Ok(None);
            }
        }
        return Ok(Some(factors));
    };
    if add.len() > 8 {
        return Ok(None);
    }
    let mut common: Vec<(Rational, i64)> = Vec::new();
    let mut terms = Vec::new();
    for &term in add {
        let Some(f) = Factors::read(ctx, term)? else {
            return Ok(None);
        };
        if !f.numerator.is_empty() {
            return Ok(None);
        }
        for (root, power) in f.affine.iter().filter(|(_, p)| *p < 0) {
            if let Some((_, p)) = common.iter_mut().find(|(r, _)| r == root) {
                *p = (*p).min(*power);
            } else {
                common.push((root.clone(), *power));
            }
        }
        terms.push(f);
    }
    if common.is_empty() || common.iter().map(|(_, p)| -*p).sum::<i64>() > 2 {
        return Ok(None);
    }
    let run = ctx.run();
    let mut numerator = Poly::zero();
    for f in terms {
        let mut roots = f.affine;
        for (r, p) in &common {
            if let Some((_, old)) = roots.iter_mut().find(|(s, _)| s == r) {
                *old -= p;
            } else {
                roots.push((r.clone(), -p));
            }
        }
        if roots.iter().map(|(_, p)| p).sum::<i64>() > 2 {
            return Ok(None);
        }
        let mut term = Poly::constant(f.scale);
        for (r, p) in roots {
            let factor = Poly::new(vec![r.negate(), Rational::ONE]);
            for _ in 0..p {
                term = term.multiply(&factor, run)?;
            }
        }
        numerator = numerator.add(&term, run)?;
    }
    let mut factors = Factors {
        scale: Rational::ONE,
        affine: common,
        numerator: Vec::new(),
    };
    let constant = numerator.coefficient(0);
    let linear = numerator.coefficient(1);
    if numerator.degree() == Some(2) {
        if !factors.quadratic_coefficients(ctx, constant, linear, numerator.coefficient(2), 1)? {
            return Ok(None);
        }
    } else if numerator.degree() == Some(1) {
        let root = constant.negate().divide(&linear, run)?;
        factors.scale = linear;
        if !factors.root(root, 1) {
            return Ok(None);
        }
    } else {
        factors.scale = constant;
    }
    Ok(Some(factors))
}
