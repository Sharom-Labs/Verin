//! Limits of special functions along a real tail, after resolving the
//! tendency and real domain of the argument.

use verin_kernel::{BuiltinFunction, Expr, FactBits, Integer, NodeView, Rational};

use super::{Answer, Evidence, Outcome, Stop, attempt, gruntz::Gruntz, soften};
use crate::derivative::{
    complete_gamma,
    named::{Named, NamedFunctions},
};

/// Finite or infinite real limits of the three entire Gaussian functions.
pub(super) fn error_function_tail(
    method: &mut Gruntz<'_, '_>,
    e: Expr,
) -> Result<Option<Outcome>, Stop> {
    error_function_tail_inner(method, e, 2)
}

fn error_function_tail_inner(
    method: &mut Gruntz<'_, '_>,
    e: Expr,
    depth: u8,
) -> Result<Option<Outcome>, Stop> {
    let ctx = method.ctx;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    // Negative arguments normalize to -f(x) or 2-f(x). Handle the two
    // affine wrappers without accepting any unrelated varying term.
    if depth > 0
        && let &[a, b] = arguments
    {
        let integer = |e| match ctx.view(e) {
            Ok(NodeView::Integer(n)) => n.to_i64(),
            _ => None,
        };
        let (coefficient, term) = if let Some(n) = integer(a) {
            (n, b)
        } else if let Some(n) = integer(b) {
            (n, a)
        } else {
            (0, e)
        };
        if (function == BuiltinFunction::Multiply.id() && coefficient == -1)
            || (function == BuiltinFunction::Add.id() && coefficient == 2)
        {
            let neg = coefficient == -1;
            if let Some(result) = error_function_tail_inner(method, term, depth - 1)? {
                return Ok(Some(match (neg, result) {
                    (true, Outcome::Value(value)) => {
                        Outcome::Value(ctx.multiply(ctx.integer(Integer::from_i64(-1))?, value)?)
                    }
                    (false, Outcome::Value(value)) => {
                        Outcome::Value(ctx.add(ctx.integer(Integer::from_i64(2))?, value)?)
                    }
                    (true, Outcome::PositiveInfinity) => Outcome::NegativeInfinity,
                    (true, Outcome::NegativeInfinity) => Outcome::PositiveInfinity,
                    (_, infinity) => infinity,
                }));
            }
        }
    }
    let &[x] = arguments else { return Ok(None) };
    let Some(
        head @ (Named::ErrorFunction
        | Named::ComplementaryErrorFunction
        | Named::ImaginaryErrorFunction),
    ) = NamedFunctions::default().of(ctx, function)
    else {
        return Ok(None);
    };
    if !super::outcome::is_real(ctx, x)? {
        return Ok(None);
    }
    let up = match soften(method.limit(x))? {
        Some(Outcome::PositiveInfinity) => true,
        Some(Outcome::NegativeInfinity) => false,
        _ => return Ok(None),
    };
    let exact = |n| ctx.integer(Integer::from_i64(n)).map(Outcome::Value);
    let (answer, theorem) = match (head, up) {
        (Named::ErrorFunction, true) => (exact(1)?, "Verin.Rules.errorFunctionAtTop"),
        (Named::ErrorFunction, false) => (exact(-1)?, "Verin.Rules.errorFunctionAtBot"),
        (Named::ComplementaryErrorFunction, true) => {
            (exact(0)?, "Verin.Rules.complementaryErrorFunctionAtTop")
        }
        (Named::ComplementaryErrorFunction, false) => {
            (exact(2)?, "Verin.Rules.complementaryErrorFunctionAtBot")
        }
        (Named::ImaginaryErrorFunction, true) => (
            Outcome::PositiveInfinity,
            "Verin.Rules.imaginaryErrorFunctionAtTop",
        ),
        (Named::ImaginaryErrorFunction, false) => (
            Outcome::NegativeInfinity,
            "Verin.Rules.imaginaryErrorFunctionAtBot",
        ),
        _ => unreachable!(),
    };
    method.cite(theorem);
    Ok(Some(answer))
}

pub(super) fn at_top(method: &mut Gruntz<'_, '_>, e: Expr) -> Result<Option<Answer>, Stop> {
    let ctx = method.ctx;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    let named = NamedFunctions::default().of(ctx, function);
    if let Some(outcome) = integral_tail(method, e)? {
        return Ok(Some(Answer {
            outcome,
            conditions: Vec::new(),
            cites: method.cites.clone(),
        }));
    }
    if let Some(head) = named
        && let Some(outcome) = jacobi_at_top(method, head, arguments)?
    {
        return Ok(Some(Answer {
            outcome,
            conditions: Vec::new(),
            cites: method.cites.clone(),
        }));
    }
    if let Some(head) = named
        && let Some(outcome) = bessel_airy_at_top(method, head, arguments)?
    {
        return Ok(Some(Answer {
            outcome,
            conditions: Vec::new(),
            cites: method.cites.clone(),
        }));
    }
    if named == Some(Named::Polylog) {
        let &[z, s] = arguments else { return Ok(None) };
        if !method.mentions(s)?
            && ctx.facts(s)?.is_finite_scalar()
            && ctx.facts(s)?.bits.contains(FactBits::POSITIVE)
            && super::outcome::is_real(ctx, z)?
            && matches!(soften(method.limit(z))?, Some(Outcome::NegativeInfinity))
        {
            // For fixed s>0, the Mellin integral for -Li_s(-r) on
            // [0, log r] bounds it below by (log r)^s/(2 Γ(s+1)).
            return Ok(Some(Answer {
                outcome: Outcome::NegativeInfinity,
                conditions: Vec::new(),
                cites: method.cites.clone(),
            }));
        }
        return Ok(None);
    }
    if named == Some(Named::LambertW) {
        let &[z, k] = arguments else {
            return Ok(None);
        };
        let z_limit = if super::outcome::is_real(ctx, z)? {
            soften(method.limit(z))?
        } else {
            None
        };
        let tail = match (ctx.view(k)?, z_limit) {
            (NodeView::Integer(n), Some(Outcome::PositiveInfinity)) if n.is_zero() => {
                // The increasing inverse of w exp(w) is unbounded above.
                Some(Outcome::PositiveInfinity)
            }
            (NodeView::Integer(n), Some(Outcome::Value(value)))
                if n.to_i64() == Some(-1)
                    && matches!(ctx.view(value)?, NodeView::Integer(n) if n.is_zero())
                    && matches!(soften(method.sign(z))?, Some(-1)) =>
            {
                // On the decreasing branch w≤−1, w exp(w) tends to zero
                // from below only when w tends to negative infinity.
                Some(Outcome::NegativeInfinity)
            }
            _ => None,
        };
        return Ok(tail.map(|outcome| Answer {
            outcome,
            conditions: Vec::new(),
            cites: method.cites.clone(),
        }));
    }
    let Some(
        head @ (Named::GammaFunction
        | Named::LogGamma
        | Named::GammaLower
        | Named::GammaUpper
        | Named::ZetaFunction),
    ) = named
    else {
        return Ok(None);
    };
    let x = arguments[0];
    let shape = arguments.get(1).copied();
    if head == Named::ZetaFunction && shape.is_some() {
        return Ok(None);
    }
    if let Some(shape) = shape
        && (method.mentions(shape)? || !ctx.facts(shape)?.is_finite_scalar())
    {
        return Ok(None);
    }
    if !super::outcome::is_real(ctx, x)?
        || !matches!(soften(method.limit(x))?, Some(Outcome::PositiveInfinity))
    {
        return Ok(None);
    }
    let mut conditions = Vec::new();
    let (outcome, theorem) = match head {
        Named::GammaFunction => (Outcome::PositiveInfinity, "Verin.Rules.gammaFunctionAtTop"),
        Named::LogGamma => (Outcome::PositiveInfinity, "Verin.Rules.logGammaAtTop"),
        Named::ZetaFunction => (
            Outcome::Value(ctx.integer(Integer::ONE)?),
            "Verin.Rules.zetaAtTop",
        ),
        Named::GammaUpper => (
            Outcome::Value(ctx.integer(Integer::ZERO)?),
            "Verin.Rules.gammaUpperAtTop",
        ),
        Named::GammaLower => {
            let Some(shape) = shape else { return Ok(None) };
            let Some(value) = attempt(Named::GammaFunction.call(ctx, &[shape]))? else {
                return Ok(None);
            };
            complete_gamma::conditions(ctx, Named::GammaFunction, &[shape], &mut conditions)?;
            (Outcome::Value(value), "Verin.Rules.gammaLowerAtTop")
        }
        _ => unreachable!(),
    };
    let mut cites = method.cites.clone();
    cites.push(theorem);
    Ok(Some(Answer {
        outcome,
        conditions,
        cites,
    }))
}

/// The sine, cosine, exponential, logarithmic, and Fresnel integrals at a
/// real infinity.
pub(super) fn integral_tail(method: &mut Gruntz<'_, '_>, e: Expr) -> Result<Option<Outcome>, Stop> {
    let NodeView::Call {
        function,
        arguments: &[x],
    } = method.ctx.view(e)?
    else {
        return Ok(None);
    };
    match NamedFunctions::default().of(method.ctx, function) {
        Some(
            head @ (Named::SineIntegral
            | Named::CosineIntegral
            | Named::FresnelSine
            | Named::FresnelCosine
            | Named::HyperbolicSineIntegral
            | Named::HyperbolicCosineIntegral
            | Named::ExponentialIntegral
            | Named::LogarithmicIntegral),
        ) => integral_real_tail(method, head, x),
        _ => Ok(None),
    }
}

fn integral_real_tail(
    method: &mut Gruntz<'_, '_>,
    head: Named,
    x: Expr,
) -> Result<Option<Outcome>, Stop> {
    let ctx = method.ctx;
    if !super::outcome::is_real(ctx, x)? {
        return Ok(None);
    }
    let approach = soften(method.limit(x))?;
    if head == Named::LogarithmicIntegral
        && let Some(Outcome::Value(value)) = approach
        && matches!(ctx.view(value)?, NodeView::Integer(n) if n.is_zero())
        && soften(method.sign(x))? == Some(1)
    {
        method.cite("Verin.Rules.logarithmicIntegralTendstoZero");
        return Ok(Some(Outcome::Value(ctx.integer(Integer::ZERO)?)));
    }
    let sign = match approach {
        Some(Outcome::PositiveInfinity) => 1,
        Some(Outcome::NegativeInfinity) => -1,
        _ => return Ok(None),
    };
    let rational = |n, d| ctx.rational(Rational::from_i128_ratio(n, d)?);
    let constant = |name| {
        ctx.construct(
            ctx.registry().function(name).expect("registered constant"),
            &[],
        )
    };
    // Dirichlet's integral tends to π/2 and the normalized Fresnel
    // integrals to 1/2. Oddness gives their negative tails. The tails
    // left over from the Laplace integrals are O(1/|x|) by integration
    // by parts, so these are ordinary limits, not Abel values only.
    Ok(Some(match (head, sign) {
        (Named::SineIntegral, _) => {
            Outcome::Value(ctx.multiply(constant("pi")?, rational(sign, 2)?)?)
        }
        (Named::FresnelSine | Named::FresnelCosine, _) => Outcome::Value(rational(sign, 2)?),
        // Ci(x) is minus the real oscillatory tail, with +iπ added at −x.
        (Named::CosineIntegral, 1) => Outcome::Value(ctx.integer(Integer::ZERO)?),
        (Named::CosineIntegral, -1) => {
            Outcome::Value(ctx.multiply(constant("I")?, constant("pi")?)?)
        }
        (Named::HyperbolicSineIntegral, _) => Outcome::infinite(sign as i8),
        (
            Named::HyperbolicCosineIntegral
            | Named::ExponentialIntegral
            | Named::LogarithmicIntegral,
            1,
        ) => Outcome::PositiveInfinity,
        (Named::ExponentialIntegral, -1) => Outcome::Value(ctx.integer(Integer::ZERO)?),
        _ => return Ok(None),
    }))
}

/// Real Jacobi limits at fixed rational parameter. For m<1 the phase
/// advances without bound. An eventually continuous argument is required
/// to infer oscillation: a discontinuous one could hit just period points.
fn jacobi_at_top(
    method: &mut Gruntz<'_, '_>,
    head: Named,
    arguments: &[Expr],
) -> Result<Option<Outcome>, Stop> {
    if !matches!(
        head,
        Named::JacobiSn | Named::JacobiCn | Named::JacobiDn | Named::JacobiAmplitude
    ) {
        return Ok(None);
    }
    let &[x, m] = arguments else { return Ok(None) };
    let ctx = method.ctx;
    let parameter = match ctx.view(m)? {
        NodeView::Integer(i) => Rational::from_integer(i.clone()),
        NodeView::Rational(q) => q.clone(),
        _ => return Ok(None),
    };
    if parameter.signum() < 0 || parameter > Rational::ONE || !super::outcome::is_real(ctx, x)? {
        return Ok(None);
    }
    let sign: i8 = match soften(method.limit(x))? {
        Some(Outcome::PositiveInfinity) => 1,
        Some(Outcome::NegativeInfinity) => -1,
        _ => return Ok(None),
    };
    if parameter == Rational::ONE {
        let exact = match head {
            Named::JacobiSn => ctx.integer(Integer::from_i64(i64::from(sign)))?,
            Named::JacobiCn | Named::JacobiDn => ctx.integer(Integer::ZERO)?,
            Named::JacobiAmplitude => {
                let pi = ctx.registry().function("pi").expect("registered pi");
                let half = ctx.rational(
                    Rational::from_i128_ratio(i128::from(sign), 2)
                        .map_err(verin_kernel::Error::from)?,
                )?;
                ctx.multiply(half, ctx.construct(pi, &[])?)?
            }
            _ => unreachable!(),
        };
        return Ok(Some(Outcome::Value(exact)));
    }
    if head == Named::JacobiAmplitude {
        return Ok(Some(Outcome::infinite(sign)));
    }
    let high = ctx.integer(Integer::ONE)?;
    if head == Named::JacobiDn && parameter.is_zero() {
        return Ok(Some(Outcome::Value(high)));
    }
    if !super::exp_log(ctx, x)? {
        return Ok(None);
    }
    let low = if head == Named::JacobiDn {
        let minus = ctx.integer(Integer::from_i64(-1))?;
        let radicand = ctx.add(high, ctx.multiply(minus, m)?)?;
        ctx.construct_builtin(BuiltinFunction::Sqrt, &[radicand])?
    } else {
        ctx.integer(Integer::from_i64(-1))?
    };
    Ok(Some(Outcome::NoLimit(Evidence::Oscillation { low, high })))
}

/// Only real rays and fixed real orders are used here. On the negative
/// ray the Airy solutions are linear combinations of J at orders ±1/3
/// with prefactors O(sqrt(|x|)); their positive arguments grow as
/// |x|^(3/2), so both solutions decay as O(|x|^(-1/4)). The
/// K tail and its Hankel rotation decay as exp(-x)/sqrt(x) and 1/sqrt(x)
/// respectively; the spherical normalization adds another 1/sqrt(x).
/// The Ai connection to K then decays as well. For I at fixed order,
/// the coefficients of its defining series are eventually positive;
/// a positive term with higher exponent dominates the finite prefix.
/// For Bi even the positive initial slope gives an unbounded lower bound.
fn bessel_airy_at_top(
    method: &mut Gruntz<'_, '_>,
    head: Named,
    arguments: &[Expr],
) -> Result<Option<Outcome>, Stop> {
    let ctx = method.ctx;
    let x = match (head, arguments) {
        (Named::AiryAi | Named::AiryBi, [x]) => *x,
        (
            Named::BesselJ
            | Named::BesselY
            | Named::BesselI
            | Named::BesselK
            | Named::HankelFirst
            | Named::HankelSecond
            | Named::SphericalJ
            | Named::SphericalY,
            [x, order],
        ) => {
            if method.mentions(*order)?
                || !ctx.facts(*order)?.is_finite_scalar()
                || !super::outcome::is_real(ctx, *order)?
            {
                return Ok(None);
            }
            *x
        }
        _ => return Ok(None),
    };
    if !super::outcome::is_real(ctx, x)? {
        return Ok(None);
    }
    let ray = soften(method.limit(x))?;
    Ok(match ray {
        Some(Outcome::PositiveInfinity) if matches!(head, Named::BesselI | Named::AiryBi) => {
            Some(Outcome::PositiveInfinity)
        }
        Some(Outcome::PositiveInfinity) => Some(Outcome::Value(ctx.integer(Integer::ZERO)?)),
        Some(Outcome::NegativeInfinity) if matches!(head, Named::AiryAi | Named::AiryBi) => {
            Some(Outcome::Value(ctx.integer(Integer::ZERO)?))
        }
        _ => None,
    })
}
