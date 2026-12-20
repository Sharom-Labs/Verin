//! Exact real-axis semicircles and positive-axis keyholes. A convergent
//! improper integral is not a principal value: an indentation is allowed
//! only after proving that the requested real component is removable.
use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, NodeView, Rational, StandardDomain, SymbolOptions,
    Value,
};

use super::path::{Path, infinity, rational as endpoint};
use crate::{
    build::{self, Builder, Expressible, logarithms::absolute_argument},
    dependence::Dependence,
    field::{Field, ParameterField, RationalField},
    polynomial::{self as p, Pair, Polynomial},
    rational, reading,
};

mod endpoint_wave;
mod log_moments;
pub(super) mod numeric_log;
pub(super) mod numeric_wave;
mod reciprocal;
mod residues;

type Q = Polynomial<Rational>;

#[derive(Clone, Copy)]
enum Weight {
    Unit,
    Log {
        absolute: bool,
        power: usize,
        argument: Expr,
    },
    Fourier {
        mode: B,
        argument: Expr,
    },
    DampedWave {
        mode: B,
        decay: Expr,
        angle: Expr,
    },
}

fn read(k: &RationalField<'_, '_>, x: Expr, e: Expr) -> Result<Option<Pair<Rational>>, Error> {
    let dep = &mut Dependence::new(x);
    let ctx = k.ctx;
    if !reading::parameters(ctx, dep, e)?.is_some_and(|p| p.is_empty()) {
        return Ok(None);
    }
    let field = &ParameterField::new(ctx, 0);
    let f = reading::read(field, dep, &[], e)?;
    if f.denominator.is_zero() {
        return Ok(None);
    }
    let (Some(a), Some(d)) = (
        field.rational_coefficients(&f.numerator),
        field.rational_coefficients(&f.denominator),
    ) else {
        field.check()?;
        return Ok(None);
    };
    rational::lowest_terms(k, &Q::new(k, a), &Q::new(k, d)).map(Some)
}

fn peel(b: &Builder<'_, '_>, e: Expr) -> Result<(Weight, Expr), Error> {
    let ctx = b.ctx;
    let terms = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Multiply.id() => arguments,
        _ => std::slice::from_ref(&e),
    };
    for (i, &term) in terms.iter().enumerate() {
        let (term, power) = match ctx.view(term)? {
            NodeView::Call {
                function,
                arguments: [base, exponent],
            } if function == B::Power.id() => {
                let Some(power @ 1..=8) = reading::integer_exponent(ctx, *exponent)? else {
                    continue;
                };
                (*base, power as usize)
            }
            _ => (term, 1),
        };
        let NodeView::Call {
            function,
            arguments: [argument],
        } = ctx.view(term)?
        else {
            continue;
        };
        let mut sign = 1;
        let weight = if function == B::Log.id() {
            let (argument, absolute) = if let Some(inner) = absolute_argument(b, *argument)? {
                (inner, true)
            } else {
                (*argument, false)
            };
            Weight::Log {
                absolute,
                power,
                argument,
            }
        } else if power == 1
            && let Some(mode) = [B::Sin, B::Cos, B::Exp]
                .into_iter()
                .find(|h| h.id() == function)
        {
            let mut argument = *argument;
            let mut mode = mode;
            if mode != B::Exp {
                let (rest, turn) = quarter_turn(b, argument)?;
                argument = rest;
                let sine = mode == B::Sin;
                if turn % 2 == 1 {
                    mode = if sine { B::Cos } else { B::Sin };
                }
                if turn == 2 || (turn == 3 && sine) || (turn == 1 && !sine) {
                    sign = -1;
                }
            }
            Weight::Fourier { mode, argument }
        } else {
            continue;
        };
        let mut factors = terms.to_vec();
        factors.remove(i);
        let mut weight = weight;
        if let Weight::Fourier { mode, argument } = weight {
            for (j, &other) in factors.iter().enumerate() {
                let NodeView::Call {
                    function,
                    arguments: &[u],
                } = ctx.view(other)?
                else {
                    continue;
                };
                if mode != B::Exp && function == B::Exp.id() {
                    weight = Weight::DampedWave {
                        mode,
                        decay: u,
                        angle: argument,
                    };
                } else if mode == B::Exp && (function == B::Sin.id() || function == B::Cos.id()) {
                    weight = Weight::DampedWave {
                        mode: if function == B::Sin.id() {
                            B::Sin
                        } else {
                            B::Cos
                        },
                        decay: argument,
                        angle: u,
                    };
                } else {
                    continue;
                }
                factors.remove(j);
                break;
            }
        }
        if sign < 0 {
            factors.push(b.integer(-1)?);
        }
        return Ok((weight, b.multiply(&factors)?));
    }
    Ok((Weight::Unit, e))
}

/// Remove exact multiples of pi/2 from a phase. Rotating before the
/// affine read preserves parity about a half-line endpoint and proves
/// zeros at rational removable poles without rounding pi.
fn quarter_turn(b: &Builder<'_, '_>, argument: Expr) -> Result<(Expr, i64), Error> {
    let ctx = b.ctx;
    let terms = match ctx.view(argument)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() => arguments,
        NodeView::Call { .. } => std::slice::from_ref(&argument),
        _ => return Ok((argument, 0)),
    };
    let k = &RationalField { ctx };
    let mut pi_coefficient = k.zero();
    let mut rest = Vec::new();
    for &term in terms {
        let candidate = match ctx.view(term)? {
            NodeView::Call {
                function,
                arguments,
            } if function == B::Multiply.id() => arguments.iter().copied().find(|&x| is_pi(ctx, x)),
            NodeView::Call { arguments: [], .. } if is_pi(ctx, term) => Some(term),
            _ => None,
        };
        if let Some(pi) = candidate
            && let Some(factor) = strip_factor(b, term, pi)?
            && let Some(q) = endpoint(ctx, factor)?
        {
            pi_coefficient = k.add(&pi_coefficient, &q)?;
        } else {
            rest.push(term);
        }
    }
    if pi_coefficient.is_zero() {
        return Ok((argument, 0));
    }
    let turns = k.multiply(&pi_coefficient, &k.integer(2)?)?;
    let Some(turn) = turns.numerator().to_i64().filter(|_| turns.is_integer()) else {
        return Ok((argument, 0));
    };
    Ok((b.add(&rest)?, turn.rem_euclid(4)))
}

fn is_pi(ctx: &Ctx<'_>, value: Expr) -> bool {
    matches!(ctx.view(value), Ok(NodeView::Call { function, arguments: [] })
        if Some(function) == ctx.registry().function("pi"))
}

fn strip_factor(b: &Builder<'_, '_>, e: Expr, common: Expr) -> Result<Option<Expr>, Error> {
    if e == common {
        return b.integer(1).map(Some);
    }
    if let NodeView::Call {
        function,
        arguments,
    } = b.ctx.view(e)?
    {
        if function == B::Multiply.id()
            && let Some(j) = arguments.iter().position(|v| *v == common)
        {
            let mut factors = arguments.to_vec();
            factors.remove(j);
            return b.multiply(&factors).map(Some);
        }
        if function == B::Add.id() {
            let mut terms = Vec::new();
            for &v in arguments {
                let Some(w) = strip_factor(b, v, common)? else {
                    return Ok(None);
                };
                terms.push(w);
            }
            return b.add(&terms).map(Some);
        }
    }
    Ok(None)
}

/// An absolute logarithm on an improper path can require several
/// real cells in a primitive, even when one contour decides the value.
pub(super) fn prefers_contour(ctx: &Ctx<'_>, e: Expr, path: Path) -> Result<bool, Error> {
    fn has_magnitude(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(e)?
        else {
            return Ok(false);
        };
        if function == B::Magnitude.id() {
            return Ok(true);
        }
        if function == B::Multiply.id() || function == B::Power.id() {
            for &argument in arguments {
                if has_magnitude(ctx, argument)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    if infinity(ctx, path.a)? == 0 && infinity(ctx, path.b)? == 0 {
        return Ok(false);
    }
    let e = match ctx.view(e)? {
        NodeView::Guarded { value, .. } => value,
        _ => e,
    };
    let factors = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Multiply.id() => arguments,
        _ => std::slice::from_ref(&e),
    };
    for &factor in factors {
        let term = match ctx.view(factor)? {
            NodeView::Call {
                function,
                arguments: &[base, _],
            } if function == B::Power.id() => base,
            _ => factor,
        };
        if let NodeView::Call {
            function,
            arguments: &[argument],
        } = ctx.view(term)?
            && function == B::Log.id()
            && has_magnitude(ctx, argument)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn expand_shift(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    let Some(expand) = ctx.operation("expand") else {
        return Ok(e);
    };
    match ctx.call(expand, &[Value::Expr(e)])? {
        Value::Expr(value) => ctx.force(value),
        _ => Ok(e),
    }
}

fn density(
    b: &Builder<'_, '_>,
    k: &RationalField<'_, '_>,
    e: Expr,
    shifted: bool,
) -> Result<Option<(Weight, Q, Q)>, Error> {
    let ctx = b.ctx;
    let input = match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => {
            // A nonzero rational exclusion removes at most finitely many
            // points. The contour must still prove ordinary convergence
            // there from the reduced integrand, not take a principal value.
            let zero = b.integer(0)?;
            for &condition in conditions {
                let NodeView::Call {
                    function,
                    arguments: [left, right],
                } = ctx.view(condition)?
                else {
                    return Ok(None);
                };
                if function != B::NotEqual.id() {
                    return Ok(None);
                }
                let difference = if *right == zero {
                    *left
                } else {
                    b.add(&[*left, b.multiply(&[b.integer(-1)?, *right])?])?
                };
                let mut exclusion = read(k, b.variable, difference)?;
                if shifted && exclusion.is_none() {
                    exclusion = read(k, b.variable, expand_shift(ctx, difference)?)?;
                }
                if !exclusion.is_some_and(|(a, _)| !a.is_zero()) {
                    return Ok(None);
                }
            }
            value
        }
        _ => e,
    };
    let (mut weight, r) = peel(b, input)?;
    let mut fraction = read(k, b.variable, r)?;
    if shifted {
        if fraction.is_none() {
            fraction = read(k, b.variable, expand_shift(ctx, r)?)?;
        }
        // Expand the weight's argument, not the weighted product. This
        // collects terms such as a - (a + t) without turning one weighted
        // rational function into a sum of separate contour requests.
        match &mut weight {
            Weight::Log { argument, .. } | Weight::Fourier { argument, .. } => {
                *argument = expand_shift(ctx, *argument)?;
            }
            Weight::DampedWave { decay, angle, .. } => {
                *decay = expand_shift(ctx, *decay)?;
                *angle = expand_shift(ctx, *angle)?;
            }
            Weight::Unit => {}
        }
    }
    Ok(fraction.map(|(a, d)| (weight, a, d)))
}

pub(super) fn integrate(
    ctx: &Ctx<'_>,
    e: Expr,
    x: Expr,
    domain: Option<Expr>,
    mut path: Path,
    problem: Expr,
) -> Result<Option<Expr>, Error> {
    let (mut lo, mut hi) = (infinity(ctx, path.a)?, infinity(ctx, path.b)?);
    if lo == hi {
        return Ok(None);
    }
    let reverse = lo > hi;
    if reverse {
        if path.set {
            return Ok(None);
        }
        std::mem::swap(&mut lo, &mut hi);
        std::mem::swap(&mut path.a, &mut path.b);
    }
    if !path.interior_in(ctx, domain)? {
        return Ok(None);
    }
    let b = Builder {
        ctx,
        variable: x,
        parameters: vec![],
        real: true,
    };
    let zero = b.integer(0)?;
    let origin = if lo < 0 && hi == 0 {
        Some((path.b, -1))
    } else if lo == 0 && hi > 0 {
        Some((path.a, 1))
    } else if lo < 0 && hi > 0 {
        None
    } else {
        return Ok(None);
    };
    let half = match origin {
        Some((value, direction)) => endpoint(ctx, value)?.map(|a| (a, direction)),
        None => None,
    };
    let untranslated = origin.filter(|_| half.is_none());
    let k = &RationalField { ctx };
    if untranslated.is_some() && !path.real(ctx)? {
        return Ok(None);
    }
    let original = density(&b, k, e, false)?;
    // An unweighted density over Q can use the variable-endpoint
    // primitive directly. Otherwise try translating the integrand and
    // all its guards to a real coordinate centered on the endpoint.
    let mut half = half;
    let mut untranslated = untranslated;
    let (b, weight, a, d) = match (original, untranslated) {
        (Some((weight @ Weight::Unit, a, d)), _) | (Some((weight, a, d)), None) => {
            (b, weight, a, d)
        }
        (_, Some((origin, direction))) => {
            let Some(reals) = ctx.registry().function("Reals") else {
                return Ok(None);
            };
            let coordinate = ctx.fresh_symbol(
                2,
                SymbolOptions {
                    domain: Some(ctx.construct(reals, &[])?),
                    ..Default::default()
                },
            )?;
            let translated =
                verin_rewriting::substitute_exact(ctx, e, &[(x, b.add(&[coordinate, origin])?)])?;
            let b = Builder {
                variable: coordinate,
                ..b
            };
            let Some((weight, a, d)) = density(&b, k, translated, true)? else {
                return Ok(None);
            };
            half = Some((Rational::ZERO, direction));
            untranslated = None;
            (b, weight, a, d)
        }
        _ => return Ok(None),
    };
    let x = b.variable;
    if a.is_zero() {
        return Ok(Some(zero));
    }
    // Absolute convergence for unweighted rational functions and logs;
    // the Fourier case also admits degree gap one by Jordan's lemma.
    let gap = d.degree_or_zero().saturating_sub(a.degree_or_zero());
    if d.degree_or_zero() > 24 {
        return Ok(None);
    }
    let Some(pi) = ctx.registry().function("pi") else {
        return Ok(None);
    };
    let pi = ctx.construct(pi, &[])?;
    let Some(i) = ctx.registry().function("I") else {
        return Ok(None);
    };
    let i = ctx.construct(i, &[])?;
    let contour = residues::Contour { b: &b, k, i, pi };
    let result = match weight {
        Weight::Unit if gap >= 2 => {
            if let Some((origin, direction)) = &half {
                let (a, d) = chart(k, [&a, &d], origin, *direction)?;
                contour.keyhole(&a, &d, 0, zero, None)?
            } else if let Some((origin, direction)) = untranslated {
                contour.rational_ray(&a, &d, origin, i64::from(direction))?
            } else {
                contour.semicircle(&a, &d, None)?
            }
        }
        Weight::Log {
            absolute,
            power: 1,
            argument,
        } if gap == 1 => {
            if let Some((origin, direction)) = &half {
                even_log_ray(
                    &contour,
                    x,
                    argument,
                    [&a, &d],
                    origin,
                    *direction,
                    absolute,
                )?
            } else {
                match read(k, x, argument)? {
                    Some((u, v))
                        if unit_log_at_infinity(k, &u, &v, absolute)
                            && u.degree_or_zero() + v.degree_or_zero() <= 12 =>
                    {
                        contour.logarithmic_semicircle(&a, &d, [&u, &v], absolute)?
                    }
                    _ => None,
                }
            }
        }
        Weight::Log {
            absolute,
            power,
            argument,
        } if gap >= 2 => {
            let value = if let Some((scale, branch, degree)) = logarithmic_monomial(k, x, argument)?
            {
                log_moments::evaluate(
                    &contour,
                    [&a, &d],
                    (&scale, &branch, degree),
                    half.as_ref(),
                    absolute,
                    power,
                )?
            } else if power > 1 {
                log_moments::projective(
                    &contour,
                    x,
                    argument,
                    [&a, &d],
                    half.as_ref(),
                    absolute,
                    power,
                )?
            } else if power == 1 {
                if let Some((origin, direction)) = &half {
                    let value = even_log_ray(
                        &contour,
                        x,
                        argument,
                        [&a, &d],
                        origin,
                        *direction,
                        absolute,
                    )?;
                    match value {
                        Some(_) => value,
                        None => log_moments::projective(
                            &contour,
                            x,
                            argument,
                            [&a, &d],
                            half.as_ref(),
                            absolute,
                            power,
                        )?,
                    }
                } else {
                    let real_factors = if absolute {
                        whole_log_rational(&contour, x, argument, &a, &d)?
                    } else {
                        None
                    };
                    match real_factors {
                        Some(value) => Some(value),
                        None => match read(k, x, argument)? {
                            Some((u, v))
                                if !u.is_zero()
                                    && u.degree_or_zero() + v.degree_or_zero() <= 12 =>
                            {
                                contour.logarithmic_semicircle(&a, &d, [&u, &v], absolute)?
                            }
                            _ => None,
                        },
                    }
                }
            } else {
                None
            };
            if value.is_none() {
                log_moments::rational_boundary(
                    &contour,
                    x,
                    argument,
                    [&a, &d],
                    half.as_ref(),
                    absolute,
                    power,
                )?
            } else {
                value
            }
        }
        Weight::Log {
            absolute,
            power,
            argument,
        } if power >= 2 => log_moments::projective(
            &contour,
            x,
            argument,
            [&a, &d],
            half.as_ref(),
            absolute,
            power,
        )?,
        Weight::DampedWave { mode, decay, angle } => {
            let Some(half) = &half else {
                return Ok(None);
            };
            let Some(decay) = affine(k, x, decay)? else {
                return Ok(None);
            };
            let Some(angle) = affine(k, x, angle)? else {
                return Ok(None);
            };
            endpoint_wave::damped_oscillatory(&contour, [&a, &d], half, [decay, angle], mode)?
        }
        Weight::Fourier { mode, argument } => {
            let (argument, turn) = if mode == B::Exp {
                let Some(real) = strip_factor(&b, argument, i)? else {
                    let Some((mut omega, phase)) = affine(k, x, argument)? else {
                        let Some(half) = &half else {
                            return Ok(None);
                        };
                        let Some(parts) = complex_affine(&b, argument, i)? else {
                            return Ok(None);
                        };
                        let value = endpoint_wave::damped_oscillatory(
                            &contour,
                            [&a, &d],
                            half,
                            parts,
                            mode,
                        )?;
                        return orient(&b, value, reverse);
                    };
                    let direction = omega.signum();
                    if (direction > 0 && hi > 0) || (direction < 0 && lo < 0) {
                        // On the growing ray x=s*t, A/D is asymptotic to
                        // lc(A)/lc(D) * s^(deg(A)-deg(D)) * t^(deg(A)-deg(D)).
                        // Its sign is eventually fixed and the exponential
                        // dominates every power of t; a tail primitive
                        // diverges in the direction of traversal.
                        let odd = (a.degree_or_zero() ^ d.degree_or_zero()) & 1 != 0;
                        let negative = (a.leading_coefficient(k).signum()
                            != d.leading_coefficient(k).signum())
                            ^ (direction < 0 && !odd);
                        let head = if negative {
                            B::NegativeInfinity
                        } else {
                            B::Infinity
                        };
                        let end = if direction > 0 { path.b } else { path.a };
                        let value = ctx.construct_builtin(head, &[])?;
                        return super::symbolic::divergence(ctx, problem, end, "both", value)
                            .map(Some);
                    }
                    let Some((origin, direction)) = &half else {
                        return Ok(None);
                    };
                    let phase = k.add(&phase, &k.multiply(&omega, origin)?)?;
                    if *direction < 0 {
                        omega = omega.negate();
                    }
                    let (a, d) = chart(k, [&a, &d], origin, *direction)?;
                    let value = endpoint_wave::damped(&contour, [&a, &d], &omega, &phase)?;
                    return orient(&b, value, reverse);
                };
                quarter_turn(&b, real)?
            } else {
                (argument, 0)
            };
            if gap == 0 {
                return Ok(None);
            }
            let mut sine_orientation = None;
            let mut complex_orientation = None;
            let (a, d, wave, negative) =
                if let Some((mut omega, mut phase)) = affine(k, x, argument)? {
                    let (a, d) = if let Some((origin, direction)) = &half {
                        phase = k.add(&phase, &k.multiply(&omega, origin)?)?;
                        if *direction < 0 {
                            omega = omega.negate();
                        }
                        chart(k, [&a, &d], origin, *direction)?
                    } else {
                        (a, d)
                    };
                    if half.is_some() && (!phase.is_zero() || !even_projection(k, &a, &d, mode)?) {
                        let value =
                            endpoint_wave::oscillatory(&contour, [&a, &d], &omega, &phase, mode)?;
                        let value = match (value, turn) {
                            (Some(v), turn) if turn != 0 => {
                                Some(b.multiply(&[ctx.power(i, b.integer(turn)?)?, v])?)
                            }
                            (v, _) => v,
                        };
                        return orient(&b, value, reverse);
                    }
                    let negative = omega.signum() < 0;
                    if negative {
                        omega = omega.negate();
                        phase = phase.negate();
                    }
                    let root = if mode == B::Sin {
                        Some(k.negate(&k.divide(&phase, &omega)?)?)
                    } else {
                        None
                    };
                    (
                        a,
                        d,
                        residues::Wave {
                            mode,
                            omega: b.rational(&omega)?,
                            phase: b.rational(&phase)?,
                            root,
                        },
                        negative,
                    )
                } else {
                    let Some((mut omega, mut phase)) = real_affine(&b, argument)? else {
                        return Ok(None);
                    };
                    let (a, d) = if let Some((origin, direction)) = &half {
                        phase = b.add(&[phase, b.multiply(&[omega, b.rational(origin)?])?])?;
                        if phase != zero && !super::path::proved(ctx, B::Equal, phase, zero)? {
                            return Ok(None);
                        }
                        phase = zero;
                        if *direction < 0 {
                            omega = b.multiply(&[b.integer(-1)?, omega])?;
                        }
                        let (a, d) = chart(k, [&a, &d], origin, *direction)?;
                        if !even_projection(k, &a, &d, mode)? {
                            return Ok(None);
                        }
                        (a, d)
                    } else {
                        (a, d)
                    };
                    let negative = super::path::proved(ctx, B::Less, omega, zero)?;
                    if negative {
                        omega = b.multiply(&[b.integer(-1)?, omega])?;
                        phase = b.multiply(&[b.integer(-1)?, phase])?;
                    } else if !super::path::proved(ctx, B::Greater, omega, zero)? {
                        // For zero phase the projection is even (cos) or
                        // odd (sin) in omega. At zero frequency cosine
                        // needs absolute decay. Sine vanishes identically
                        // there: the orientation factor supplies zero,
                        // even if the auxiliary arc does not vanish.
                        if half.is_none() && gap >= 2 && (phase != zero || mode == B::Exp) {
                            // Compute F(|omega|) at zero phase, then use
                            // F(-w) = conjugate(F(w)) for real rational R.
                            complex_orientation = Some((b.function("sign", omega)?, phase));
                            phase = zero;
                        } else {
                            if phase != zero || mode == B::Exp || mode == B::Cos && gap < 2 {
                                return Ok(None);
                            }
                            if mode == B::Sin {
                                sine_orientation = Some(b.function("sign", omega)?);
                            }
                        }
                        omega = ctx.construct_builtin(B::Magnitude, &[omega])?;
                    }
                    let mode = if complex_orientation.is_some() {
                        B::Exp
                    } else {
                        mode
                    };
                    let root = if mode == B::Sin && phase == zero {
                        Some(k.zero())
                    } else {
                        None
                    };
                    (
                        a,
                        d,
                        residues::Wave {
                            mode,
                            omega,
                            phase,
                            root,
                        },
                        negative,
                    )
                };
            let Some(mut result) = contour.semicircle(&a, &d, Some(&wave))? else {
                return Ok(None);
            };
            if negative {
                if mode == B::Sin {
                    result = b.multiply(&[b.integer(-1)?, result])?;
                }
                if mode == B::Exp {
                    result = b.function("conjugate", result)?;
                }
            }
            if let Some((orientation, phase)) = complex_orientation {
                let real = b.function("real_part", result)?;
                let imaginary =
                    b.multiply(&[orientation, b.function("imaginary_part", result)?])?;
                if mode == B::Exp {
                    result = b.add(&[real, b.multiply(&[i, imaginary])?])?;
                    let phase = ctx.construct_builtin(B::Exp, &[b.multiply(&[i, phase])?])?;
                    result = b.multiply(&[phase, result])?;
                } else {
                    let c = ctx.construct_builtin(B::Cos, &[phase])?;
                    let s = ctx.construct_builtin(B::Sin, &[phase])?;
                    result = if mode == B::Cos {
                        b.add(&[
                            b.multiply(&[c, real])?,
                            b.multiply(&[b.integer(-1)?, s, imaginary])?,
                        ])?
                    } else {
                        b.add(&[b.multiply(&[s, real])?, b.multiply(&[c, imaginary])?])?
                    };
                }
            }
            if let Some(orientation) = sine_orientation {
                result = b.multiply(&[orientation, result])?;
            }
            if half.is_some() {
                result = b.divide(result, b.integer(2)?)?;
            }
            if turn != 0 {
                result = b.multiply(&[ctx.power(i, b.integer(turn)?)?, result])?;
            }
            Some(result)
        }
        _ => None,
    };
    orient(&b, result, reverse)
}

fn orient(b: &Builder<'_, '_>, value: Option<Expr>, reverse: bool) -> Result<Option<Expr>, Error> {
    if reverse {
        value.map(|v| b.multiply(&[b.integer(-1)?, v])).transpose()
    } else {
        Ok(value)
    }
}

fn even_projection(k: &RationalField<'_, '_>, a: &Q, d: &Q, mode: B) -> Result<bool, Error> {
    if mode == B::Exp {
        return Ok(false);
    }
    let left = p::multiply(k, &reflect(k, a), d)?;
    let right = p::multiply(k, a, &reflect(k, d))?;
    Ok(if mode == B::Cos {
        left == right
    } else {
        left == p::negate(k, &right)?
    })
}

/// Parse affine arguments with exact real coefficients without guessing
/// a symbolic sign or treating an x-dependent quantity as a constant.
fn affine_terms(b: &Builder<'_, '_>, argument: Expr) -> Result<Option<(Expr, Expr)>, Error> {
    let ctx = b.ctx;
    let terms = match ctx.view(argument)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() => arguments,
        _ => std::slice::from_ref(&argument),
    };
    let mut dep = Dependence::new(b.variable);
    let mut linear = Vec::new();
    let mut constant = Vec::new();
    for &term in terms {
        if !dep.mentions(ctx, term)? {
            constant.push(term);
        } else if let Some(c) = strip_factor(b, term, b.variable)?
            && !dep.mentions(ctx, c)?
        {
            linear.push(c);
        } else {
            return Ok(None);
        }
    }
    if linear.is_empty() {
        return Ok(None);
    }
    Ok(Some((b.add(&linear)?, b.add(&constant)?)))
}

fn real_affine(b: &Builder<'_, '_>, argument: Expr) -> Result<Option<(Expr, Expr)>, Error> {
    let Some((slope, offset)) = affine_terms(b, argument)? else {
        return Ok(None);
    };
    let ctx = b.ctx;
    for value in [slope, offset] {
        if !ctx
            .facts(value)?
            .domain
            .standard
            .contains(StandardDomain::REALS)
        {
            return Ok(None);
        }
    }
    Ok(Some((slope, offset)))
}

fn even_log_ray(
    contour: &residues::Contour<'_, '_, '_>,
    x: Expr,
    argument: Expr,
    rational: [&Q; 2],
    origin: &Rational,
    direction: i32,
    absolute: bool,
) -> Result<Option<Expr>, Error> {
    let k = contour.k;
    let Some((u, v)) = read(k, x, argument)? else {
        return Ok(None);
    };
    if u.is_zero() || u.degree_or_zero() + v.degree_or_zero() > 12 {
        return Ok(None);
    }
    let (a, d) = chart(k, rational, origin, direction)?;
    let (u, v) = chart(k, [&u, &v], origin, direction)?;
    let reflected = |a: &Q, d: &Q| p::multiply(k, &reflect(k, a), d);
    let even = |a: &Q, d: &Q| -> Result<bool, Error> {
        Ok(reflected(a, d)? == p::multiply(k, a, &reflect(k, d))?)
    };
    let gap = d.degree_or_zero().saturating_sub(a.degree_or_zero());
    if gap == 1 && !unit_log_at_infinity(k, &u, &v, absolute) {
        return Ok(None);
    }
    let left = reflected(&a, &d)?;
    let right = p::multiply(k, &a, &reflect(k, &d))?;
    let is_even = left == right;
    // An odd rational factor can reflect against an odd real logarithm.
    // Invert the argument exactly and prove positivity before using the
    // identity for a principal logarithm.
    if !is_even && left == p::negate(k, &right)? {
        let inverse_left = p::multiply(k, &reflect(k, &u), &u)?;
        let inverse_right = p::multiply(k, &reflect(k, &v), &v)?;
        let reciprocal = inverse_left == inverse_right
            || absolute && inverse_left == p::negate(k, &inverse_right)?;
        if reciprocal && (absolute || positive_on_line(k, &u, &v)?) {
            let value = contour.logarithmic_semicircle(&a, &d, [&u, &v], absolute)?;
            return value
                .map(|v| contour.b.divide(v, contour.b.integer(2)?))
                .transpose();
        }
    }
    let (a, d, divisor) = if is_even {
        (a, d, 2)
    } else {
        let Some((a, d)) = reciprocal::fold(k, [&a, &d], [&u, &v], absolute)? else {
            return Ok(None);
        };
        if a.is_zero() {
            return contour.b.integer(0).map(Some);
        }
        if !even(&a, &d)? {
            return Ok(None);
        }
        (a, d, 4)
    };
    let signed = reflected(&u, &v)?;
    let direct = p::multiply(k, &u, &reflect(k, &v))?;
    if signed != direct && (!absolute || signed != p::negate(k, &direct)?) {
        return Ok(None);
    }
    let Some(value) = contour.logarithmic_semicircle(&a, &d, [&u, &v], absolute)? else {
        return Ok(None);
    };
    contour
        .b
        .divide(value, contour.b.integer(divisor)?)
        .map(Some)
}

/// The requested logarithm and its auxiliary analytic weights have no
/// constant or log(z) term at infinity in this case.
fn unit_log_at_infinity(k: &RationalField<'_, '_>, u: &Q, v: &Q, absolute: bool) -> bool {
    if u.is_zero() || u.degree() != v.degree() {
        return false;
    }
    let (u, v) = (u.leading_coefficient(k), v.leading_coefficient(k));
    u == v || absolute && u == v.negate()
}

fn positive_on_line(k: &RationalField<'_, '_>, u: &Q, v: &Q) -> Result<bool, Error> {
    use verin_polynomials::RationalPolynomial;
    if u.leading_coefficient(k).signum() != v.leading_coefficient(k).signum() {
        return Ok(false);
    }
    for poly in [u, v] {
        let (_, integer) = RationalPolynomial::new(poly.coefficients().to_vec())
            .content_and_primitive_part(k.ctx.run())
            .map_err(crate::polynomial_error)?;
        if integer
            .real_root_count(None, None, k.ctx.run())
            .map_err(crate::polynomial_error)?
            != Some(0)
        {
            return Ok(false);
        }
    }
    Ok(true)
}

/// For a rational argument with only rational real zeros and poles,
/// log|arg| splits exactly into real logarithms. Evaluate each on the
/// whole line, translating its own branch point, and only add the
/// answers when every separated integral converges.
fn whole_log_rational(
    contour: &residues::Contour<'_, '_, '_>,
    x: Expr,
    argument: Expr,
    numerator: &Q,
    denominator: &Q,
) -> Result<Option<Expr>, Error> {
    use rational::Factoring;
    let k = contour.k;
    let b = contour.b;
    let Some((a, d)) = read(k, x, argument)? else {
        return Ok(None);
    };
    if a.is_zero() || a.degree_or_zero() + d.degree_or_zero() > 12 {
        return Ok(None);
    }
    let mut terms = Vec::new();
    let scale = k
        .divide(&a.leading_coefficient(k), &d.leading_coefficient(k))?
        .abs();
    if scale != k.one() {
        let Some(moment) = contour.semicircle(numerator, denominator, None)? else {
            return Ok(None);
        };
        terms.push(b.multiply(&[b.logarithm(b.rational(&scale)?, false)?, moment])?);
    }
    for (poly, sign) in [(a, 1_i64), (d, -1)] {
        for (j, factor) in p::square_free(k, &poly)?.into_iter().enumerate() {
            for linear in k.irreducible_factors(&factor)? {
                if linear.degree() != Some(1) {
                    return Ok(None);
                }
                let root = k.divide(
                    &linear.coefficient(k, 0).negate(),
                    &linear.coefficient(k, 1),
                )?;
                let mut rays = Vec::with_capacity(2);
                for direction in [-1, 1] {
                    let (a, d) = chart(k, [numerator, denominator], &root, direction)?;
                    let Some(value) =
                        contour.keyhole(&a, &d, 1, b.integer(0)?, Some((&k.one(), 1)))?
                    else {
                        return Ok(None);
                    };
                    rays.push(value);
                }
                terms.push(b.multiply(&[b.integer(sign * (j as i64 + 1))?, b.add(&rays)?])?);
            }
        }
    }
    b.add(&terms).map(Some)
}

/// Recognize c*(x-r)^n in reduced rational coordinates. The next
/// coefficient determines the only possible r; verify by translation.
fn logarithmic_monomial(
    k: &RationalField<'_, '_>,
    x: Expr,
    argument: Expr,
) -> Result<Option<(Rational, Rational, i64)>, Error> {
    let Some((u, v)) = read(k, x, argument)? else {
        return Ok(None);
    };
    let (p, sign) = match (u.degree(), v.degree()) {
        (Some(1..=12), Some(0)) => (&u, 1),
        (Some(0), Some(1..=12)) => (&v, -1),
        _ => return Ok(None),
    };
    let Some(center) = pure_linear_power(k, p)? else {
        return Ok(None);
    };
    let scale = k.divide(&u.leading_coefficient(k), &v.leading_coefficient(k))?;
    Ok(Some((scale, center, sign * p.degree_or_zero() as i64)))
}

/// Detect a polynomial whose sole root is rational and has full multiplicity.
fn pure_linear_power(k: &RationalField<'_, '_>, p: &Q) -> Result<Option<Rational>, Error> {
    let n = p.degree_or_zero();
    let lead = p.leading_coefficient(k);
    let center = k.negate(&k.divide(
        &p.coefficient(k, n - 1),
        &k.multiply(&lead, &k.integer(n as i64)?)?,
    )?)?;
    if n > 1 {
        let (translated, _) = chart(k, [p, &Q::zero()], &center, 1)?;
        if translated.coefficients()[..n].iter().any(|c| !c.is_zero()) {
            return Ok(None);
        }
    }
    Ok(Some(center))
}

fn affine(
    k: &RationalField<'_, '_>,
    x: Expr,
    argument: Expr,
) -> Result<Option<(Rational, Rational)>, Error> {
    let Some((u, v)) = read(k, x, argument)? else {
        return Ok(None);
    };
    if u.degree() != Some(1) || v.degree() != Some(0) {
        return Ok(None);
    }
    let denominator = v.coefficient(k, 0);
    Ok(Some((
        k.divide(&u.coefficient(k, 1), &denominator)?,
        k.divide(&u.coefficient(k, 0), &denominator)?,
    )))
}

// No distributive expansion is needed: read the affine slope and
// offset first, then split each constant into its Gaussian parts.
fn complex_affine(
    b: &Builder<'_, '_>,
    argument: Expr,
    i: Expr,
) -> Result<Option<[(Rational, Rational); 2]>, Error> {
    let Some((slope, offset)) = affine_terms(b, argument)? else {
        return Ok(None);
    };
    let ctx = b.ctx;
    let split = |e| -> Result<Option<(Rational, Rational)>, Error> {
        let terms = match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() => arguments,
            _ => std::slice::from_ref(&e),
        };
        let mut real = vec![];
        let mut imaginary = vec![];
        for &term in terms {
            if let Some(v) = strip_factor(b, term, i)? {
                imaginary.push(v);
            } else {
                real.push(term);
            }
        }
        let re = endpoint(ctx, b.add(&real)?)?;
        let im = endpoint(ctx, b.add(&imaginary)?)?;
        Ok(re.zip(im))
    };
    let (Some((decay, omega)), Some((offset, phase))) = (split(slope)?, split(offset)?) else {
        return Ok(None);
    };
    Ok(Some([(decay, offset), (omega, phase)]))
}

// Write the normalized positive ray as x=origin+direction*t. The
// reversed physical traversal on the left ray cancels the negative dx.
fn chart(
    k: &RationalField<'_, '_>,
    [a, d]: [&Q; 2],
    origin: &Rational,
    direction: i32,
) -> Result<(Q, Q), Error> {
    let affine = Q::new(k, vec![origin.clone(), k.integer(i64::from(direction))?]);
    let translate = |v: &Q| -> Result<Q, Error> {
        if origin.is_zero() {
            return Ok(if direction > 0 {
                v.clone()
            } else {
                reflect(k, v)
            });
        }
        let mut value = Q::zero();
        for c in v.coefficients().iter().rev() {
            value = p::add(
                k,
                &p::multiply(k, &value, &affine)?,
                &Q::constant(k, c.clone()),
            )?;
        }
        Ok(value)
    };
    Ok((translate(a)?, translate(d)?))
}

fn reflect(k: &RationalField<'_, '_>, a: &Q) -> Q {
    Q::new(
        k,
        a.coefficients()
            .iter()
            .enumerate()
            .map(|(i, v)| if i % 2 == 0 { v.clone() } else { v.negate() })
            .collect(),
    )
}

/// Independent quadrature input: compactify each ray, without isolating
/// poles or computing residues. Quadrature must still certify smoothness
/// of each panel of the transformed quotient.
pub(super) fn unit_panels(
    ctx: &Ctx<'_>,
    body: Expr,
    lower: Option<&Rational>,
    upper: Option<&Rational>,
) -> Result<Option<Vec<Expr>>, Error> {
    let k = &RationalField { ctx };
    let u = ctx.slot(0)?;
    let Some((a, d)) = read(k, u, body)? else {
        return Ok(None);
    };
    let gap = d.degree_or_zero().saturating_sub(a.degree_or_zero());
    if !a.is_zero() && gap < 2 {
        return Ok(None);
    }
    if d.degree_or_zero() > 24 {
        return Ok(None);
    }
    let b = Builder {
        ctx,
        variable: u,
        parameters: vec![],
        real: true,
    };
    if a.is_zero() {
        return Ok(Some(vec![b.integer(0)?]));
    }
    let complement = Q::new(k, vec![k.one(), k.integer(-1)?]);
    let ray = |origin: &Rational, direction: i64| {
        // x = origin + direction*u/(1-u). Its Jacobian in the
        // positively oriented ray is (1-u)^-2 after reflection.
        let x = Q::new(
            k,
            vec![origin.clone(), k.subtract(&k.integer(direction)?, origin)?],
        );
        let homogenize = |v: &Q| {
            let mut value = Q::zero();
            let mut scale = Q::constant(k, k.one());
            for c in v.coefficients().iter().rev() {
                value = p::add(k, &p::multiply(k, &value, &x)?, &p::scale(k, &scale, c)?)?;
                scale = p::multiply(k, &scale, &complement)?;
            }
            Ok::<_, Error>(value)
        };
        let a = p::multiply(
            k,
            &homogenize(&a)?,
            &p::power(k, &complement, (gap - 2) as u32)?,
        )?;
        b.divide(
            build::polynomial(k, &b, &a, u)?,
            build::polynomial(k, &b, &homogenize(&d)?, u)?,
        )
    };
    Ok(match (lower, upper) {
        (Some(a), None) => Some(vec![ray(a, 1)?]),
        (None, Some(b)) => Some(vec![ray(b, -1)?]),
        (None, None) => Some(vec![ray(&Rational::ZERO, -1)?, ray(&Rational::ZERO, 1)?]),
        _ => None,
    })
}
