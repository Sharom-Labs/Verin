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
    pub shift: i64,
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

fn extract(
    ctx: &Ctx<'_>,
    body: Expr,
    upper: Expr,
) -> Result<Option<(FunctionId, Expr, i64)>, Error> {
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
    let Some(index) = factors.iter().position(|&(_, p)| p > 0) else {
        return Ok(None);
    };
    let other = factors[index].0;
    factors[index].1 -= 1;
    let k = ctx.slot(0)?;
    for arg in [k, sub(ctx, upper, k)?] {
        let Some((_, p)) = factors.iter_mut().find(|(e, p)| *e == arg && *p < 0) else {
            return Ok(None);
        };
        *p += 1;
    }
    let mut shift = None;
    for &(argument, power) in &factors {
        if power < 0
            && let Some((t, 1)) = crate::geometric::affine(ctx, argument, 0)?
            && t >= 0
        {
            shift = Some(t);
            break;
        }
    }
    let Some(t) = shift else { return Ok(None) };
    let shifted = ctx.add(k, int(ctx, t)?)?;
    for arg in [shifted, sub(ctx, sub(ctx, other, int(ctx, t)?)?, k)?] {
        let Some((_, p)) = factors.iter_mut().find(|(e, p)| *e == arg && *p < 0) else {
            return Ok(None);
        };
        *p += 1;
    }
    if factors.iter().any(|(_, p)| *p != 0)
        || !crate::binder::slotless_scalar(ctx, upper)?
        || !crate::binder::slotless_scalar(ctx, other)?
    {
        return Ok(None);
    }
    Ok(Some((factorial, other, t)))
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
    let Some((factorial, other, t)) = extract(ctx, body, upper)? else {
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
    let shifted_top = ctx.add(upper, int(ctx, t)?)?;
    if truth(ctx, ctx.construct_builtin(B::LessOrEqual, &[zero, upper])?)? != Truth::True {
        return Ok(None);
    }
    // Cancel shared additive terms before the decision. In particular the
    // exact order of n+t and n+c must not hinge on generic inequalities.
    let difference = sub(ctx, other, shifted_top)?;
    let difference = match ctx.view(shifted_top)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() => {
            let mut difference = other;
            for &arg in arguments {
                difference = sub(ctx, difference, arg)?;
            }
            difference
        }
        _ => difference,
    };
    if truth(
        ctx,
        ctx.construct_builtin(B::LessOrEqual, &[zero, difference])?,
    )? != Truth::True
        && truth(
            ctx,
            ctx.construct_builtin(B::LessOrEqual, &[shifted_top, other])?,
        )? != Truth::True
    {
        return Ok(None);
    }
    let factorial = |n| ctx.construct(factorial, &[n]);
    let result = div(
        ctx,
        factorial(ctx.add(upper, other)?)?,
        ctx.multiply(
            factorial(shifted_top)?,
            factorial(sub(ctx, other, int(ctx, t)?)?)?,
        )?,
    )?;
    Ok(Some(Answer {
        value: result,
        other,
        shift: t,
    }))
}

/// First-order creative telescoping for U(n,k) = C(n,k) C(m,k+t).
/// Relative to U(n+1,k), the n-shift term has ratio (N-k)/N, N=n+1.
/// Its k-shift has ratio (N-k)(m-t-k)/((k+1)(k+t+1)). The
/// degree-two k-ansatz -k(k+t) clears that denominator. Matching the
/// constant and linear terms in k gives
///     N(N+t) U(n+1,k) - N(N+m) U(n,k)
///       = Delta_k [-k(k+t) U(n+1,k)].
/// Zero extension outside support and zero lower flux are valid for
/// n,m,t nonnegative, m>=t. Normalize with C(n+m,m-t) (the recurrence
/// with base C(m,t)); R is the certificate of the normalized summand.
pub(super) fn witness(ctx: &Ctx<'_>, t: i64) -> Result<Expr, Error> {
    let k = ctx.slot(2)?;
    let np = ctx.add(ctx.slot(0)?, int(ctx, 1)?)?;
    let shift = int(ctx, t)?;
    let numerator = neg(ctx, ctx.multiply(k, ctx.add(k, shift)?)?)?;
    let denominator = ctx.multiply(np, ctx.add(np, shift)?)?;
    ctx.lambda(3, div(ctx, numerator, denominator)?)
}

/// Replay the formal identity over Q[n,m,k], without sampling or
/// substituting the caller's possibly equal outer parameters.
pub(super) fn verify_identity(ctx: &Ctx<'_>, t: i64) -> Result<bool, Error> {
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
    let mp_minus_k = affine([-t, 0, 1, -1])?;
    let total = affine([1, 1, 1, 0])?;
    let k = affine([0, 0, 0, 1])?;
    let np_shift = affine([1 + t, 1, 0, 0])?;
    let k_shift = affine([t, 0, 0, 1])?;
    let left = [
        np.multiply(&np_shift, run).map_err(error)?,
        np_minus_k.multiply(&total, run).map_err(error)?.negate(),
    ];
    let right = [
        k.multiply(&k_shift, run).map_err(error)?,
        np_minus_k
            .multiply(&mp_minus_k, run)
            .map_err(error)?
            .negate(),
    ];
    let combine = |p: [Poly; 2]| ring(p.iter().flat_map(|p| p.terms().iter().cloned()).collect());
    Ok(combine(left)? == combine(right)?)
}
