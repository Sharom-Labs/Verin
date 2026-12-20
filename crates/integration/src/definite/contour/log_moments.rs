//! Logarithmic moments of rational powers of linear coordinates.
use super::*;

pub(super) fn evaluate(
    contour: &residues::Contour<'_, '_, '_>,
    [a, d]: [&Q; 2],
    (scale, branch, degree): (&Rational, &Rational, i64),
    half: Option<&(Rational, i32)>,
    absolute: bool,
    power: usize,
) -> Result<Option<Expr>, Error> {
    let b = contour.b;
    let k = contour.k;
    let dilation = b.logarithm(b.rational(&scale.abs())?, false)?;
    let exponent = b.integer(degree)?;
    let multiplier = if degree == 1 {
        None
    } else {
        Some(b.ctx.power(exponent, b.integer(power as i64)?)?)
    };
    let evaluate_ray = |direction| {
        let (a, d) = chart(k, [a, d], branch, direction)?;
        let sign = if degree % 2 == 0 { 1 } else { direction };
        let principal_negative = !absolute && sign * scale.signum() < 0;
        let shift = if principal_negative {
            b.add(&[dilation, b.multiply(&[contour.pi, contour.i])?])?
        } else {
            dilation
        };
        let moment = contour.keyhole(
            &a,
            &d,
            power,
            if multiplier.is_some() {
                b.divide(shift, exponent)?
            } else {
                shift
            },
            (!principal_negative).then_some((scale, degree)),
        )?;
        match (moment, multiplier) {
            (Some(v), Some(m)) => b.multiply(&[m, v]).map(Some),
            (v, _) => Ok(v),
        }
    };
    if let Some((origin, direction)) = half {
        if origin != branch {
            return Ok(None);
        }
        evaluate_ray(*direction)
    } else {
        let (Some(p), Some(n)) = (evaluate_ray(1)?, evaluate_ray(-1)?) else {
            return Ok(None);
        };
        b.add(&[p, n]).map(Some)
    }
}

/// A projective change t=(x-zero)/(x-pole) sends the two branch points
/// to 0 and infinity. On the real projective line it is one-to-one;
/// use the absolute Jacobian because the integral has real measure.
pub(super) fn projective(
    contour: &residues::Contour<'_, '_, '_>,
    x: Expr,
    argument: Expr,
    [a, d]: [&Q; 2],
    half: Option<&(Rational, i32)>,
    absolute: bool,
    power: usize,
) -> Result<Option<Expr>, Error> {
    let k = contour.k;
    let Some((u, v)) = read(k, x, argument)? else {
        return Ok(None);
    };
    let Some(degree @ 1..=12) = u.degree() else {
        return Ok(None);
    };
    if v.degree() != Some(degree) {
        return Ok(None);
    }
    let (Some(zero), Some(pole)) = (pure_linear_power(k, &u)?, pure_linear_power(k, &v)?) else {
        return Ok(None);
    };
    if zero == pole {
        return Ok(None);
    }
    let scale = k.divide(&u.leading_coefficient(k), &v.leading_coefficient(k))?;
    let mut endpoint_crosses = None;
    if let Some((origin, direction)) = half {
        if *origin == zero || *origin == pole {
            // An endpoint at either branch point maps to (0,1) or
            // (1,infinity), with an extra negative ray exactly when
            // the other branch point is in the original open ray.
            // On t>0 inversion negates the log only at unit scale.
            if scale.abs() != k.one() || !absolute && scale.signum() < 0 {
                return Ok(None);
            }
            let other = if *origin == zero { &pole } else { &zero };
            endpoint_crosses = Some(k.subtract(other, origin)?.signum() == *direction);
        } else {
            // Reflection about the midpoint inverts the argument's projective
            // coordinate. A unit scale then negates the real logarithm, and
            // an even power erases that sign. With a principal logarithm
            // require a positive argument on both sides before reflecting.
            let midpoint = k.divide(&k.add(&zero, &pole)?, &k.integer(2)?)?;
            if *origin != midpoint
                || !power.is_multiple_of(2)
                || scale.abs() != k.one()
                || !absolute && (scale.signum() < 0 || !degree.is_multiple_of(2))
            {
                return Ok(None);
            }
            let (centered_a, centered_d) = chart(k, [a, d], origin, 1)?;
            if p::multiply(k, &reflect(k, &centered_a), &centered_d)?
                != p::multiply(k, &centered_a, &reflect(k, &centered_d))?
            {
                return Ok(None);
            }
        }
    }
    let numerator = Q::new(k, vec![zero.negate(), pole.clone()]);
    let denominator = Q::new(k, vec![k.one().negate(), k.one()]);
    // Homogeneous Horner evaluation of (t-1)^degree(f) f(x(t)).
    let transform = |f: &Q| -> Result<Q, Error> {
        let mut value = Q::zero();
        let mut power = Q::constant(k, k.one());
        for c in f.coefficients().iter().rev() {
            value = p::add(
                k,
                &p::multiply(k, &value, &numerator)?,
                &p::scale(k, &power, c)?,
            )?;
            power = p::multiply(k, &power, &denominator)?;
        }
        Ok(value)
    };
    // Each original infinity maps to t=1. A degree gap below two
    // leaves a pole from the Jacobian there. Only a unit limiting
    // argument gives a vanishing logarithm, with a simple zero at 1.
    let gap = d.degree_or_zero() as i64 - a.degree_or_zero() as i64;
    if gap < 2
        && (scale.abs() != k.one() || !absolute && scale.signum() < 0 || power < (2 - gap) as usize)
    {
        return Ok(None);
    }
    let mut a = transform(a)?;
    let mut d = transform(d)?;
    if gap >= 2 {
        a = p::multiply(k, &a, &p::power(k, &denominator, (gap - 2) as u32)?)?;
    } else {
        d = p::multiply(k, &d, &p::power(k, &denominator, (2 - gap) as u32)?)?;
    }
    let a = p::scale(k, &a, &k.subtract(&zero, &pole)?.abs())?;
    let (a, d) = rational::lowest_terms(k, &a, &d)?;
    // The new infinite endpoint now tests the original pole of the log
    // argument. The keyhole tests the finite branch point and any
    // surviving rational pole, independently on the two real rays.
    if d.degree_or_zero() < a.degree_or_zero() + 2 {
        return Ok(None);
    }
    if let Some(crosses) = endpoint_crosses {
        // Equality as rational densities under t -> 1/t. The sign
        // from the power of the logarithm must agree with the sign
        // of this identity before we extend either interval.
        let n = d.degree_or_zero();
        let reverse =
            |f: &Q, n: usize| Q::new(k, (0..=n).rev().map(|i| f.coefficient(k, i)).collect());
        let left = p::multiply(k, &a, &reverse(&d, n))?;
        let mut right = p::multiply(k, &reverse(&a, n - 2), &d)?;
        if !power.is_multiple_of(2) {
            right = p::negate(k, &right)?;
        }
        if left != right {
            return Ok(None);
        }
        let ray = |direction| {
            evaluate(
                contour,
                [&a, &d],
                (&scale, &k.zero(), degree as i64),
                Some(&(k.zero(), direction)),
                absolute,
                power,
            )
        };
        let Some(positive) = ray(1)? else {
            return Ok(None);
        };
        let positive = contour.b.divide(positive, contour.b.integer(2)?)?;
        return if crosses {
            match ray(-1)? {
                Some(negative) => contour.b.add(&[positive, negative]).map(Some),
                None => Ok(None),
            }
        } else {
            Ok(Some(positive))
        };
    }
    let value = evaluate(
        contour,
        [&a, &d],
        (&scale, &k.zero(), degree as i64),
        None,
        absolute,
        power,
    )?;
    match (value, half) {
        (Some(v), Some(_)) => contour.b.divide(v, contour.b.integer(2)?).map(Some),
        (value, _) => Ok(value),
    }
}

/// Reduce a logarithmic power by parts when its density is an exact
/// rational derivative. At a branch point of A the boundary vanishes
/// if G is zero there; equivalently, G·A'/A has no pole there. This
/// equivalence uses the *reduced* quotient: A'/A has simple poles with
/// nonzero residue at all zeros and poles of A. On each open piece the
/// derivative of either logarithm branch is A'/A.
pub(super) fn rational_boundary(
    contour: &residues::Contour<'_, '_, '_>,
    x: Expr,
    argument: Expr,
    density: [&Q; 2],
    half: Option<&(Rational, i32)>,
    absolute: bool,
    power: usize,
) -> Result<Option<Expr>, Error> {
    let k = contour.k;
    let b = contour.b;
    let Some((u, v)) = read(k, x, argument)? else {
        return Ok(None);
    };
    if u.is_zero() || u.degree_or_zero() + v.degree_or_zero() > 12 {
        return Ok(None);
    }
    let (u, v) = if let Some((origin, direction)) = half {
        chart(k, [&u, &v], origin, *direction)?
    } else {
        (u, v)
    };
    let du = p::derivative(k, &u)?;
    let dv = p::derivative(k, &v)?;
    let rate = p::subtract(k, &p::multiply(k, &du, &v)?, &p::multiply(k, &dv, &u)?)?;
    let uv = p::multiply(k, &u, &v)?;
    let (mut a, mut d) = if let Some((origin, direction)) = half {
        chart(k, density, origin, *direction)?
    } else {
        (density[0].clone(), density[1].clone())
    };
    let inverse = k.inverse(&d.leading_coefficient(k))?;
    a = p::scale(k, &a, &inverse)?;
    d = p::scale(k, &d, &inverse)?;
    let mut terms = Vec::with_capacity(power + 1);
    let mut scale = 1;
    for exponent in (1..=power).rev() {
        if a.is_zero() {
            break;
        }
        let reduced = rational::hermite::reduce(k, &a, &d)?;
        let (g, h) = (reduced.numerator, reduced.denominator);
        if !reduced.remaining.is_zero() || g.degree_or_zero() >= h.degree_or_zero() {
            return Ok(None);
        }
        if exponent == power && !endpoint_wave::regular(k, &h, half.is_none())? {
            return Ok(None);
        }
        (a, d) = rational::lowest_terms(k, &p::multiply(k, &g, &rate)?, &p::multiply(k, &h, &uv)?)?;
        if !endpoint_wave::regular(k, &d, half.is_none())? {
            return Ok(None);
        }
        // The infinity term is zero: G=O(1/t) and log(A)=O(log t).
        // At zero the finite boundary can be omitted if G vanishes,
        // including when the logarithm itself is singular there.
        if half.is_some() {
            let g0 = k.divide(&g.coefficient(k, 0), &h.coefficient(k, 0))?;
            if !g0.is_zero() {
                let endpoint = k.divide(&u.coefficient(k, 0), &v.coefficient(k, 0))?;
                let log = b.logarithm(b.rational(&endpoint.abs())?, false)?;
                let log = if !absolute && endpoint.signum() < 0 {
                    b.add(&[log, b.multiply(&[contour.i, contour.pi])?])?
                } else {
                    log
                };
                let log_power = b.ctx.power(log, b.integer(exponent as i64)?)?;
                terms.push(b.multiply(&[b.integer(-scale)?, b.rational(&g0)?, log_power])?);
            }
        }
        scale *= -(exponent as i64);
    }
    if !a.is_zero() {
        let value = if half.is_some() {
            contour.keyhole(&a, &d, 0, b.integer(0)?, None)?
        } else {
            contour.semicircle(&a, &d, None)?
        };
        let Some(value) = value else {
            return Ok(None);
        };
        terms.push(b.multiply(&[b.integer(scale)?, value])?);
    }
    b.add(&terms).map(Some)
}
