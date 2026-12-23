//! A first-order WZ proof for the Vandermonde convolution family. The
//! summand is recognized in factorial form, with the original bounds and
//! factorial domain checked before its finite-support extension is used.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, FunctionId, NodeView, StandardDomain, Truth,
};

use crate::{div, int, neg, sub, truth};

use super::term::factorial_factor;

pub(super) struct Answer {
    pub value: Expr,
    pub other: Expr,
}

fn collect(
    ctx: &Ctx<'_>,
    e: Expr,
    factorial: FunctionId,
    power: i64,
    factors: &mut Vec<(Expr, i64)>,
    fuel: &mut u8,
) -> Result<bool, Error> {
    if *fuel == 0 {
        return Ok(false);
    }
    *fuel -= 1;
    if let Some((arg, exponent)) = factorial_factor(ctx, e, factorial)? {
        if let Some((_, p)) = factors.iter_mut().find(|(a, _)| *a == arg) {
            // Do not hide an original factorial domain by canceling it.
            if p.signum() != (power * exponent).signum() {
                return Ok(false);
            }
            *p += power * exponent;
        } else {
            factors.push((arg, power * exponent));
        }
        return Ok(true);
    }
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Multiply.id() => {
            for &arg in arguments {
                if !collect(ctx, arg, factorial, power, factors, fuel)? {
                    return Ok(false);
                }
            }
            true
        }
        NodeView::Call {
            function,
            arguments: [base, n],
        } if function == B::Power.id() => {
            let NodeView::Integer(n) = ctx.view(*n)? else {
                return Ok(false);
            };
            let Some(n) = n
                .to_i64()
                .and_then(|n| n.checked_mul(power))
                .filter(|n| *n != 0 && n.unsigned_abs() <= 2)
            else {
                return Ok(false);
            };
            collect(ctx, *base, factorial, n, factors, fuel)?
        }
        _ => false,
    })
}

fn extract(ctx: &Ctx<'_>, body: Expr, upper: Expr) -> Result<Option<(FunctionId, Expr)>, Error> {
    let Some(factorial) = ctx.registry().function("factorial") else {
        return Ok(None);
    };
    let NodeView::Lambda { arity: 1, body } = ctx.view(body)? else {
        return Ok(None);
    };
    let mut factors = Vec::new();
    if !collect(ctx, body, factorial, 1, &mut factors, &mut 20)? {
        return Ok(None);
    }
    let Some((_, multiplicity)) = factors.iter_mut().find(|(e, _)| *e == upper) else {
        return Ok(None);
    };
    if *multiplicity < 1 {
        return Ok(None);
    }
    *multiplicity -= 1;
    let Some((other, p)) = factors.iter_mut().find(|(_, p)| *p > 0) else {
        return Ok(None);
    };
    let other = *other;
    *p -= 1;
    let k = ctx.slot(0)?;
    for arg in [k, k, sub(ctx, upper, k)?, sub(ctx, other, k)?] {
        let Some((_, p)) = factors.iter_mut().find(|(e, _)| *e == arg) else {
            return Ok(None);
        };
        *p += 1;
    }
    if factors.iter().any(|(_, p)| *p != 0) || !ctx.facts(other)?.slots.is_empty() {
        return Ok(None);
    }
    Ok(Some((factorial, other)))
}

pub(super) fn sum(
    ctx: &Ctx<'_>,
    body: Expr,
    lower: Expr,
    upper: Expr,
) -> Result<Option<Answer>, Error> {
    let zero = int(ctx, 0)?;
    if lower != zero {
        return Ok(None);
    }
    let Some((factorial, other)) = extract(ctx, body, upper)? else {
        return Ok(None);
    };
    for n in [upper, other] {
        if !ctx
            .facts(n)?
            .domain
            .standard
            .contains(StandardDomain::INTEGERS)
        {
            return Ok(None);
        }
    }
    for (a, b) in [(zero, upper), (upper, other)] {
        if truth(ctx, ctx.construct_builtin(B::LessOrEqual, &[a, b])?)? != Truth::True {
            return Ok(None);
        }
    }
    let factorial = |n| ctx.construct(factorial, &[n]);
    let result = div(
        ctx,
        factorial(ctx.add(upper, other)?)?,
        ctx.multiply(factorial(upper)?, factorial(other)?)?,
    )?;
    Ok(Some(Answer {
        value: result,
        other,
    }))
}

/// For F(n,k) = binomial(n,k) binomial(m,k)/binomial(n+m,n),
/// F(n+1,k)-F(n,k) = Delta_k (R(n,k) F(n+1,k)). Clearing
/// (n+1)^2 gives -(n+1)m + (n+m+1)k on both sides.
/// Outside the support the unnormalized binomial is zero; the certificate
/// has zero lower flux (k=0) and zero upper flux (support has ended).
/// S(0,m)=1, proving the normalization. Keep m independent during proof,
/// even when later specializing m=n.
pub(super) fn witness(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    let k = ctx.slot(2)?;
    let np = ctx.add(ctx.slot(0)?, int(ctx, 1)?)?;
    let two = int(ctx, 2)?;
    ctx.lambda(
        3,
        div(ctx, neg(ctx, ctx.power(k, two)?)?, ctx.power(np, two)?)?,
    )
}

/// Replay the formal identity over Q[n,m,k], without sampling or
/// substituting the caller's possibly equal outer parameters.
pub(super) fn verify_identity(ctx: &Ctx<'_>) -> Result<bool, Error> {
    use verin_kernel::Rational;
    use verin_polynomials::{
        Monomial, MonomialOrder, MultivariateRationalPolynomial as Poly, PolynomialError,
    };

    let error = |e| match e {
        PolynomialError::Interrupted(i) => Error::from(i),
        _ => Error::new(
            verin_kernel::ErrorKind::Internal,
            "invalid WZ polynomial ring",
        ),
    };
    let run = ctx.run();
    let ring = |terms| Poly::new(3, MonomialOrder::Lexicographic, terms, run).map_err(error);
    let affine = |terms: [i64; 4]| {
        let exponents = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1]];
        ring(
            terms
                .into_iter()
                .zip(exponents)
                .filter(|(c, _)| *c != 0)
                .map(|(c, e)| {
                    (
                        Monomial::new(e.to_vec()),
                        Rational::from_integer(verin_kernel::Integer::from_i64(c)),
                    )
                })
                .collect(),
        )
    };
    let np = affine([1, 1, 0, 0])?;
    let np_minus_k = affine([1, 1, 0, -1])?;
    let mp_minus_k = affine([0, 0, 1, -1])?;
    let total = affine([1, 1, 1, 0])?;
    let k = affine([0, 0, 0, 1])?;
    let left = [
        np.multiply(&np, run).map_err(error)?,
        np_minus_k.multiply(&total, run).map_err(error)?.negate(),
    ];
    let right = [
        k.multiply(&k, run).map_err(error)?,
        np_minus_k
            .multiply(&mp_minus_k, run)
            .map_err(error)?
            .negate(),
    ];
    let combine = |p: [Poly; 2]| ring(p.iter().flat_map(|p| p.terms().iter().cloned()).collect());
    Ok(combine(left)? == combine(right)?)
}
