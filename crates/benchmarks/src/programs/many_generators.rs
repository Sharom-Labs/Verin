//! SymPy's `benchmarks/polys.py`, `TimePolyManyGens`: `Poly(x, xs)` and
//! `.is_linear` for one generator `x` of `xs = x0, ..., x(n-1)`. Verin has
//! no polynomial type at the expression level; the closest operation that
//! reads an expression as a polynomial in given generators is `degree`.

use verin::*;

use super::symbol;
use crate::session::Session;

/// `xs` and the middle one, `xs[n / 2]`.
fn generators(ctx: &Ctx<'_>, n: usize) -> Result<(Vec<Expr>, Expr), Error> {
    let xs: Vec<Expr> = (0..n)
        .map(|index| symbol(ctx, &format!("x{index}")))
        .collect::<Result<_, _>>()?;
    let x = xs[n / 2];
    Ok((xs, x))
}

fn degree(session: &Session<'_, '_>, n: usize) -> Result<String, Error> {
    let ctx = session.ctx();
    let (xs, x) = generators(ctx, n)?;
    let degree = session.measure(|| ctx.degree(x, &xs, DegreeOptions::default()))?;
    Ok(degree.to_decimal())
}

fn is_linear(session: &Session<'_, '_>, n: usize) -> Result<String, Error> {
    let ctx = session.ctx();
    let (xs, x) = generators(ctx, n)?;
    let linear = session.measure(|| {
        let degree = ctx.degree(x, &xs, DegreeOptions::default())?;
        Ok::<_, Error>(degree <= Integer::ONE)
    })?;
    Ok(linear.to_string())
}

macro_rules! programs {
    ($($name:ident: $operation:ident($n:expr);)*) => {
        $(
            pub fn $name(session: &Session<'_, '_>) -> Result<String, Error> {
                $operation(session, $n)
            }
        )*
    };
}

programs! {
    degree_1: degree(1);
    degree_10: degree(10);
    degree_100: degree(100);
    degree_500: degree(500);
    is_linear_1: is_linear(1);
    is_linear_10: is_linear(10);
    is_linear_100: is_linear(100);
    is_linear_500: is_linear(500);
}
