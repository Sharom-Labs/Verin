//! A first-order parametrized ansatz for finite support. Families provide
//! two shift quotients and a lower-endpoint factor L. Seek a flux against
//! the shifted summand with multiplier P(n,params)*L(k)/(n+1).
//!
//! If F(n,k)/F(n+1,k)=u/v and F(n+1,k+1)/F(n+1,k)=a/b,
//! the search is one exact polynomial division, in the joint ring of all
//! parameters and k. The replay instead checks a multiplication identity.

mod families;
mod polynomial;

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView};
use verin_polynomials::PolynomialError;

use crate::{div, int};

use super::{Answer, Poly, add, degree, mul, polynomial_error, shift};
use polynomial::{Ring, render};

struct Spec {
    variables: Vec<Expr>, // n, k, then independent symbolic parameters
    u: Expr,
    v: Expr,
    a: Expr,
    b: Expr,
    lower: Expr,
    recurrence: [Expr; 2],
    value: Expr,
}

struct Identity {
    left: Poly,
    right: Poly,
    lower: Poly,
    normalizer: Poly,
}

impl Spec {
    fn identity(&self, ctx: &Ctx<'_>) -> Result<Option<Identity>, Error> {
        let ring = Ring::new(ctx, &self.variables);
        let [c0, c1] = self.recurrence;
        let Some([u, v, a, b, lower, c0, c1]) =
            ring.read([self.u, self.v, self.a, self.b, self.lower, c0, c1])?
        else {
            return Ok(None);
        };
        if v.is_zero() || b.is_zero() || c1.is_zero() || degree(&c0, 1) != 0 || degree(&c1, 1) != 0
        {
            return Ok(None);
        }
        let n1 = ctx.add(self.variables[0], int(ctx, 1)?)?;
        let Some([normalizer]) = ring.read([n1])? else {
            return Ok(None);
        };
        let l1 = shift(ctx, &lower, 1, 1)?;
        let delta = mul(ctx, &a, &l1)?
            .subtract(&mul(ctx, &b, &lower)?, ctx.run())
            .map_err(polynomial_error)?;
        let recurrence = add(ctx, &mul(ctx, &c0, &u)?, &mul(ctx, &c1, &v)?)?;
        Ok(Some(Identity {
            left: mul(ctx, &normalizer, &mul(ctx, &b, &recurrence)?)?,
            right: mul(ctx, &v, &delta)?,
            lower,
            normalizer,
        }))
    }

    fn encode(&self, ctx: &Ctx<'_>, id: &Identity, multiplier: &Poly) -> Result<Answer, Error> {
        let coeffs = ctx.claim_call(B::Tuple, &self.recurrence)?;
        let numerator = render(ctx, &mul(ctx, &id.lower, multiplier)?, &self.variables)?;
        let denominator = render(ctx, &id.normalizer, &self.variables)?;
        let solution = render(ctx, multiplier, &self.variables)?;
        Ok(Answer {
            coefficients: coeffs,
            certificate: ctx.lambda(1, div(ctx, numerator, denominator)?)?,
            // A tagged tuple distinguishes this witness from the legacy
            // two-variable polynomial in a lexical lambda.
            solution: ctx.claim_call(B::Tuple, &[solution])?,
            value: Some(self.value),
        })
    }
}

pub(super) fn sum(
    ctx: &Ctx<'_>,
    body: Expr,
    lower: Expr,
    upper: Expr,
) -> Result<Option<Answer>, Error> {
    let Some(spec) = families::read(ctx, body, lower, upper)? else {
        return Ok(None);
    };
    let Some(id) = spec.identity(ctx)? else {
        return Ok(None);
    };
    if id.right.is_zero() {
        return Ok(None);
    }
    let p = match id.left.divide_exact(&id.right, ctx.run()) {
        Ok(p) if degree(&p, 1) == 0 && p.total_degree().unwrap_or(0) <= 5 => p,
        Ok(_) | Err(PolynomialError::NotDivisible) => return Ok(None),
        Err(err) => return Err(polynomial_error(err)),
    };
    spec.encode(ctx, &id, &p).map(Some)
}

pub(super) fn replay(
    ctx: &Ctx<'_>,
    body: Expr,
    lower: Expr,
    upper: Expr,
    answer: &Answer,
) -> Result<bool, Error> {
    let Some(spec) = families::read(ctx, body, lower, upper)? else {
        return Ok(false);
    };
    let NodeView::Call {
        function,
        arguments: [witness],
    } = ctx.view(answer.solution)?
    else {
        return Ok(false);
    };
    if function != B::Tuple.id() {
        return Ok(false);
    }
    let ring = Ring::new(ctx, &spec.variables);
    let Some([p]) = ring.read([*witness])? else {
        return Ok(false);
    };
    if degree(&p, 1) != 0 || p.total_degree().unwrap_or(0) > 5 {
        return Ok(false);
    }
    let Some(id) = spec.identity(ctx)? else {
        return Ok(false);
    };
    if id.right.is_zero() || id.left != mul(ctx, &p, &id.right)? {
        return Ok(false);
    }
    let expected = spec.encode(ctx, &id, &p)?;
    Ok(expected.coefficients == answer.coefficients
        && expected.certificate == answer.certificate
        && expected.solution == answer.solution
        && expected.value == answer.value)
}
