//! Independent quadrature data for oscillatory and exponentially damped rays. The bounded
//! panel is still checked by interval Taylor quadrature. Integrate the
//! omitted tail by parts and bound its remaining derivative by Cauchy's
//! estimate. No pole isolation or residues are used to calculate the value.
use super::*;

#[doc(hidden)]
pub struct NumericWavePanel {
    pub body: Expr,
    pub patch: Option<NumericWavePatch>,
    pub cutoff: Rational,
    pub panel_width: Rational,
    pub correction: Expr,
    pub error: Rational,
}

/// Replacement for a bounded segment through a removable sine zero.
#[doc(hidden)]
pub struct NumericWavePatch {
    pub body: Expr,
    pub start: Rational,
    pub end: Rational,
}

// The two component expressions are Euler's identity, not a residue
// result. An oddness flag is used only after quadrature has established
// convergence of the component on both rays.
pub(in crate::definite) fn complex_parts(
    ctx: &Ctx<'_>,
    body: Expr,
    whole_line: bool,
) -> Result<Option<[(Expr, bool); 2]>, Error> {
    let t = ctx.slot(0)?;
    let b = &Builder {
        ctx,
        variable: t,
        parameters: vec![],
        real: true,
    };
    let (
        Weight::Fourier {
            mode: B::Exp,
            argument,
        },
        rational,
    ) = peel(b, body)?
    else {
        return Ok(None);
    };
    let Some(imaginary) = ctx.registry().function("I") else {
        return Ok(None);
    };
    let Some(argument) = strip_factor(b, argument, ctx.construct(imaginary, &[])?)? else {
        return Ok(None);
    };
    let (argument, turn) = quarter_turn(b, argument)?;
    let k = &RationalField { ctx };
    let Some((a, d)) = read(k, t, rational)? else {
        return Ok(None);
    };
    let phase_zero = if let Some((_, phase)) = affine(k, t, argument)? {
        phase.is_zero()
    } else {
        let Some((slope, phase)) = real_affine(b, argument)? else {
            return Ok(None);
        };
        if endpoint(ctx, slope)?.is_none() {
            return Ok(None);
        }
        phase == b.integer(0)?
    };
    // Construct the component with a single affine weight; constructing
    // it from an expanded complex value could distribute the weight.
    let component = |mode| b.multiply(&[rational, ctx.construct_builtin(mode, &[argument])?]);
    let (mut cos_odd, mut sin_odd) = (false, false);
    if whole_line && phase_zero {
        let left = p::multiply(k, &reflect(k, &a), &d)?;
        let right = p::multiply(k, &a, &reflect(k, &d))?;
        sin_odd = left == right;
        cos_odd = left == p::negate(k, &right)?;
    }
    let cosine = (component(B::Cos)?, cos_odd);
    let sine = (component(B::Sin)?, sin_odd);
    let negate = |(e, odd)| -> Result<_, Error> { Ok((b.multiply(&[b.integer(-1)?, e])?, odd)) };
    Ok(Some(match turn {
        1 => [negate(sine)?, cosine],
        2 => [negate(cosine)?, negate(sine)?],
        3 => [sine, negate(cosine)?],
        _ => [cosine, sine],
    }))
}

pub(in crate::definite) fn panels(
    ctx: &Ctx<'_>,
    body: Expr,
    lower: Option<&Rational>,
    upper: Option<&Rational>,
    bits: u64,
) -> Result<Option<Vec<NumericWavePanel>>, Error> {
    let t = ctx.slot(0)?;
    let b = &Builder {
        ctx,
        variable: t,
        parameters: vec![],
        real: true,
    };
    let (weight, rational) = peel(b, body)?;
    let Weight::Fourier {
        mode: mode @ (B::Sin | B::Cos | B::Exp),
        argument,
    } = weight
    else {
        return Ok(None);
    };
    let k = &RationalField { ctx };
    let Some((a, d)) = read(k, t, rational)? else {
        return Ok(None);
    };
    let (omega, phase) = if let Some((omega, phase)) = affine(k, t, argument)? {
        (omega, b.rational(&phase)?)
    } else if mode != B::Exp {
        let Some((omega, phase)) = real_affine(b, argument)? else {
            return Ok(None);
        };
        let Some(omega) = endpoint(ctx, omega)?.filter(|q| !q.is_zero()) else {
            return Ok(None);
        };
        (omega, phase)
    } else {
        return Ok(None);
    };
    if a.is_zero()
        || mode != B::Exp && d.degree_or_zero() <= a.degree_or_zero()
        || d.degree_or_zero().max(a.degree_or_zero()) > 24
        || bits > 512
    {
        return Ok(None);
    }
    let zero = Rational::ZERO;
    let rays = match (lower, upper) {
        (None, None) => vec![(&zero, -1), (&zero, 1)],
        (Some(a), None) => vec![(a, 1)],
        (None, Some(b)) => vec![(b, -1)],
        _ => return Ok(None),
    };
    let mut out = Vec::new();
    for (origin, sign) in rays {
        let (a, d) = chart(k, [&a, &d], origin, sign)?;
        let offset = b.add(&[phase, b.rational(&k.multiply(&omega, origin)?)?])?;
        let omega = if sign < 0 {
            omega.negate()
        } else {
            omega.clone()
        };
        let panel = if mode == B::Exp {
            let Some(offset) = endpoint(ctx, offset)? else {
                return Ok(None);
            };
            damped(b, k, (&a, &d), (&omega, &offset), bits)?
        } else {
            ray(b, k, (&a, &d), (&omega, offset), mode, bits)?
        };
        let Some(panel) = panel else {
            return Ok(None);
        };
        out.push(panel);
    }
    Ok(Some(out))
}

fn damped(
    b: &Builder<'_, '_>,
    k: &RationalField<'_, '_>,
    (a, d): (&Q, &Q),
    (omega, phase): (&Rational, &Rational),
    bits: u64,
) -> Result<Option<NumericWavePanel>, Error> {
    if omega.signum() >= 0 {
        return Ok(None);
    }
    let decay = omega.negate();
    let (start, norm_over_lead) = leading_bound(k, a, d)?;
    let m = a.degree_or_zero().saturating_sub(d.degree_or_zero());
    let mut phase_bound = 0_u32;
    while k.integer(i64::from(phase_bound))? < *phase {
        phase_bound += 1;
        if phase_bound > 128 {
            return Ok(None);
        }
    }
    // e^phase <= 2^(2*ceil(max(phase,0))) and e^-k <= 2^-k.
    // For x >= L, x^m <= L^m exp(m*(x-L)/L); demand L >= 2m/decay.
    let target = inverse_power_of_two(k, bits as u32 + 6)?;
    let minimum = start.max(k.divide(&k.integer(2 * m as i64)?, &decay)?);
    let panel_width = k.integer(8)?.min(k.divide(&k.integer(8)?, &decay)?);
    let maximum = k.multiply(&panel_width, &k.integer(256)?)?;
    let mut steps = bits as u32 + 8 + 2 * phase_bound;
    for _ in 0..8 {
        let cutoff = minimum
            .clone()
            .max(k.divide(&k.integer(i64::from(steps))?, &decay)?);
        if cutoff > maximum {
            return Ok(None);
        }
        let mut bound = k.multiply(&k.integer(4)?, &norm_over_lead)?;
        for _ in 0..m {
            bound = k.multiply(&bound, &cutoff)?;
        }
        bound = k.divide(&bound, &decay)?;
        let error = k.multiply(&bound, &inverse_power_of_two(k, steps - 2 * phase_bound)?)?;
        if error <= target {
            let t = b.variable;
            let argument = b.add(&[b.multiply(&[b.rational(omega)?, t])?, b.rational(phase)?])?;
            let body = b.multiply(&[
                b.ctx.construct_builtin(B::Exp, &[argument])?,
                b.divide(
                    build::polynomial(k, b, a, t)?,
                    build::polynomial(k, b, d, t)?,
                )?,
            ])?;
            return Ok(Some(NumericWavePanel {
                body,
                patch: None,
                cutoff,
                panel_width,
                correction: b.integer(0)?,
                error,
            }));
        }
        steps *= 2;
    }
    Ok(None)
}

fn inverse_power_of_two(k: &RationalField<'_, '_>, n: u32) -> Result<Rational, Error> {
    Ok(
        Rational::from_integer(verin_kernel::Integer::from_i64(2).power(n, k.ctx.run())?)
            .reciprocal()?,
    )
}

fn leading_bound(k: &RationalField<'_, '_>, a: &Q, d: &Q) -> Result<(Rational, Rational), Error> {
    let m = d.degree_or_zero();
    let norm = |cs: &[Rational]| cs.iter().try_fold(k.zero(), |sum, c| k.add(&sum, &c.abs()));
    let lead = d.leading_coefficient(k).abs();
    // For every x >= start, on |z-x|=x/2 we have |z| >= x/2
    // and |D(z)| >= |lc(D)| |z|^m / 2 by leading-term dominance.
    let dominance = k.divide(
        &k.multiply(&k.integer(4)?, &norm(&d.coefficients()[..m])?)?,
        &lead,
    )?;
    Ok((
        k.integer(2)?.max(dominance),
        k.divide(&norm(a.coefficients())?, &lead)?,
    ))
}

fn ray(
    b: &Builder<'_, '_>,
    k: &RationalField<'_, '_>,
    (a, d): (&Q, &Q),
    (omega, phase): (&Rational, Expr),
    mode: B,
    bits: u64,
) -> Result<Option<NumericWavePanel>, Error> {
    let m = d.degree_or_zero();
    let gap = m - a.degree_or_zero();
    let (start, norm_over_lead) = leading_bound(k, a, d)?;
    let cutoff2 = k.divide(&k.integer((bits / 4 + 4) as i64)?, &omega.abs())?;
    let mut cutoff = start.max(cutoff2);
    let c = k.multiply(&k.integer(1_i64 << (gap + 1))?, &norm_over_lead)?;
    let target = inverse_power_of_two(k, bits as u32 + 6)?;
    let mut chosen = None;
    for _ in 0..8 {
        let mut bound = c.clone();
        for _ in 1..gap {
            bound = k.divide(&bound, &cutoff)?;
        }
        let ratio = k.divide(&k.integer(2)?, &k.multiply(&omega.abs(), &cutoff)?)?;
        for n in 1..=96 {
            k.check()?;
            bound = k.multiply(&bound, &k.multiply(&ratio, &k.integer(n as i64)?)?)?;
            let error = k.divide(&bound, &k.integer((gap + n - 1) as i64)?)?;
            if error <= target {
                chosen = Some((n, error));
                break;
            }
        }
        if chosen.is_some() {
            break;
        }
        cutoff = k.multiply(&cutoff, &k.integer(2)?)?;
    }
    let Some((count, error)) = chosen else {
        return Ok(None);
    };
    let sa = taylor(k, a, &cutoff, count)?;
    let sd = taylor(k, d, &cutoff, count)?;
    let mut jets = Vec::new();
    let (mut sin, mut cos) = (k.zero(), k.zero());
    let (mut wave_sin, mut wave_cos) = if mode == B::Sin {
        (k.one(), k.zero())
    } else {
        (k.zero(), k.one())
    };
    let mut factorial = k.integer(-1)?;
    for j in 0..count {
        let mut coefficient = sa[j].clone();
        for (l, c) in jets.iter().enumerate() {
            coefficient = k.subtract(&coefficient, &k.multiply(c, &sd[j - l])?)?;
        }
        coefficient = k.divide(&coefficient, &sd[0])?;
        jets.push(coefficient.clone());
        (wave_sin, wave_cos) = (
            k.divide(&wave_cos, omega)?,
            k.divide(&wave_sin.negate(), omega)?,
        );
        let scale = k.multiply(&factorial, &coefficient)?;
        sin = k.add(&sin, &k.multiply(&scale, &wave_sin)?)?;
        cos = k.add(&cos, &k.multiply(&scale, &wave_cos)?)?;
        factorial = k.multiply(&factorial, &k.integer(-((j + 1) as i64))?)?;
    }
    let t = b.variable;
    let argument = |x: Expr| b.add(&[b.multiply(&[b.rational(omega)?, x])?, phase]);
    let at_cutoff = argument(b.rational(&cutoff)?)?;
    let correction = b.add(&[
        b.multiply(&[
            b.rational(&sin)?,
            b.ctx.construct_builtin(B::Sin, &[at_cutoff])?,
        ])?,
        b.multiply(&[
            b.rational(&cos)?,
            b.ctx.construct_builtin(B::Cos, &[at_cutoff])?,
        ])?,
    ])?;
    let body = b.multiply(&[
        b.ctx.construct_builtin(mode, &[argument(t)?])?,
        b.divide(
            build::polynomial(k, b, a, t)?,
            build::polynomial(k, b, d, t)?,
        )?,
    ])?;
    let panel_width = k.integer(8)?.min(k.divide(&k.integer(8)?, &omega.abs())?);
    if cutoff > k.multiply(&panel_width, &k.integer(256)?)? {
        return Ok(None);
    }
    let mut error = error;
    let mut patch = None;
    if mode == B::Sin
        && let Some(phase) = endpoint(b.ctx, phase)?
    {
        let pole = k.divide(&phase.negate(), omega)?;
        if pole.signum() >= 0 && pole < cutoff {
            let linear = Q::new(k, vec![pole.negate(), k.one()]);
            let (reduced, remainder) = p::divide_with_remainder(k, d, &linear)?;
            if remainder.is_zero() {
                let Some((segment, new_error)) =
                    sine_patch(b, k, (a, &reduced), (omega, &pole), &target)?
                else {
                    return Ok(None);
                };
                error = k.add(&error, &new_error)?;
                patch = Some(segment);
            }
        }
    }
    Ok(Some(NumericWavePanel {
        body,
        patch,
        cutoff,
        panel_width,
        correction,
        error,
    }))
}

// Taylor's theorem with real remainder bounds replaces sin(omega*s)/s
// near s=0. The rest of the rational factor is bounded by shifted
// coefficient norms, without approximating or isolating any pole.
fn sine_patch(
    b: &Builder<'_, '_>,
    k: &RationalField<'_, '_>,
    (a, d): (&Q, &Q),
    (omega, pole): (&Rational, &Rational),
    target: &Rational,
) -> Result<Option<(NumericWavePatch, Rational)>, Error> {
    let a = taylor(k, a, pole, a.degree_or_zero() + 1)?;
    let d = taylor(k, d, pole, d.degree_or_zero() + 1)?;
    let norm = |cs: &[Rational]| cs.iter().try_fold(k.zero(), |s, c| k.add(&s, &c.abs()));
    if d[0].is_zero() {
        return Ok(None);
    }
    let two = k.integer(2)?;
    let mut radius = k.one().min(k.inverse(&omega.abs())?);
    let variation = norm(&d[1..])?;
    if !variation.is_zero() {
        radius = radius.min(k.divide(&d[0].abs(), &k.multiply(&two, &variation)?)?);
    }
    let start = k.zero().max(k.subtract(pole, &radius)?);
    let end = k.add(pole, &radius)?;
    // The original body outside the patch is integrated independently.
    // Avoid asking fixed-depth quadrature to resolve an arbitrarily tiny patch.
    if radius < k.divide(&k.one(), &k.integer(4096)?)? {
        return Ok(None);
    }
    let length = k.subtract(&end, &start)?;
    let mut error = k.divide(&k.multiply(&two, &norm(&a)?)?, &d[0].abs())?;
    error = k.multiply(&error, &k.multiply(&length, &omega.abs())?)?;
    let mut coefficients = Vec::new();
    let mut coefficient = omega.clone();
    let omega_squared = k.multiply(omega, omega)?;
    for j in 1_i64..=100 {
        k.check()?;
        coefficients.push(coefficient.clone());
        // Bound |omega*s|^(2j) by one in the remainder after j terms.
        let factor = k.integer((2 * j) * (2 * j + 1))?;
        error = k.divide(&error, &factor)?;
        if error <= *target {
            let s = b.add(&[b.variable, b.rational(&pole.negate())?])?;
            let square = b.ctx.power(s, b.integer(2)?)?;
            let body = b.divide(
                b.multiply(&[
                    build::polynomial(k, b, &Q::new(k, coefficients), square)?,
                    build::polynomial(k, b, &Q::new(k, a), s)?,
                ])?,
                build::polynomial(k, b, &Q::new(k, d), s)?,
            )?;
            return Ok(Some((NumericWavePatch { body, start, end }, error)));
        }
        coefficient = k.divide(&k.multiply(&coefficient, &omega_squared.negate())?, &factor)?;
    }
    Ok(None)
}

fn taylor(
    k: &RationalField<'_, '_>,
    p: &Q,
    at: &Rational,
    n: usize,
) -> Result<Vec<Rational>, Error> {
    let mut c = vec![k.zero(); n];
    for a in p.coefficients().iter().rev() {
        for j in (1..n).rev() {
            c[j] = k.add(&k.multiply(&c[j], at)?, &c[j - 1])?;
        }
        c[0] = k.add(&k.multiply(&c[0], at)?, a)?;
    }
    Ok(c)
}
