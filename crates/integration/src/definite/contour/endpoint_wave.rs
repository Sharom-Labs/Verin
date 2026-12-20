//! Rational derivative reduction before Fourier or exponential ray evaluation.
use super::*;
use verin_polynomials::RationalPolynomial;

pub(super) fn regular(k: &RationalField<'_, '_>, d: &Q, whole: bool) -> Result<bool, Error> {
    let (_, integer) = RationalPolynomial::new(d.coefficients().to_vec())
        .content_and_primitive_part(k.ctx.run())
        .map_err(crate::polynomial_error)?;
    Ok(integer
        .real_root_count((!whole).then_some(&Rational::ZERO), None, k.ctx.run())
        .map_err(crate::polynomial_error)?
        == Some(0))
}

/// If R=Y'+omega*Y with rational Y, the primitive of the weighted
/// density is exp(omega*t+phase)*Y. Its infinite boundary is zero for
/// negative omega even for a growing rational Y.
pub(super) fn damped(
    contour: &residues::Contour<'_, '_, '_>,
    [a, d]: [&Q; 2],
    omega: &Rational,
    phase: &Rational,
) -> Result<Option<Expr>, Error> {
    let k = contour.k;
    let b = contour.b;
    if omega.signum() >= 0 || a.degree_or_zero() > 64 || !regular(k, d, false)? {
        return Ok(None);
    }
    let (y, rem) = crate::risch::reduce_exponential(k, &Q::constant(k, omega.clone()), a, d)?;
    if !rem.is_zero() {
        return Ok(None);
    }
    let boundary = k.divide(&y.coefficient(k, 0).negate(), &d.coefficient(k, 0))?;
    let exp = b.ctx.construct_builtin(B::Exp, &[b.rational(phase)?])?;
    b.multiply(&[b.rational(&boundary)?, exp]).map(Some)
}

/// A mixed rate with strict exponential decay allows polynomial as well
/// as proper rational densities. Solve the two coupled real coefficient
/// equations together in Q[i]. Only a vanishing RDE remainder permits an
/// endpoint evaluation; the oscillatory factor does not remove path poles.
pub(super) fn damped_oscillatory(
    contour: &residues::Contour<'_, '_, '_>,
    rational: [&Q; 2],
    (origin, direction): &(Rational, i32),
    [(decay, offset), (omega, phase)]: [(Rational, Rational); 2],
    mode: B,
) -> Result<Option<Expr>, Error> {
    let k = contour.k;
    let b = contour.b;
    if decay.signum() * *direction >= 0 || rational[0].degree_or_zero() > 64 {
        return Ok(None);
    }
    let (a, d) = chart(k, rational, origin, *direction)?;
    if !regular(k, &d, false)? {
        return Ok(None);
    }
    let offset = k.add(&offset, &k.multiply(&decay, origin)?)?;
    let phase = k.add(&phase, &k.multiply(&omega, origin)?)?;
    let [decay, omega] = if *direction < 0 {
        [decay.negate(), omega.negate()]
    } else {
        [decay, omega]
    };
    let field =
        &crate::field::ExtensionField::new(k, &Q::new(k, vec![k.one(), k.zero(), k.one()]))?;
    let h = Polynomial::constant(field, Q::new(k, vec![decay, omega]));
    let lift = |v| p::map(k, field, v, |c| Ok(field.embed(c)));
    let (y, rem) = crate::risch::reduce_exponential(field, &h, &lift(&a)?, &lift(&d)?)?;
    if !rem.is_zero() {
        return Ok(None);
    }
    let boundary = p::scale(
        k,
        &y.coefficient(field, 0),
        &k.divide(&k.integer(-1)?, &d.coefficient(k, 0))?,
    )?;
    let re = b.rational(&boundary.coefficient(k, 0))?;
    let im = b.rational(&boundary.coefficient(k, 1))?;
    let offset = b.rational(&offset)?;
    let phase = b.rational(&phase)?;
    let ctx = b.ctx;
    let value = match mode {
        B::Exp => {
            let arg = b.add(&[offset, b.multiply(&[contour.i, phase])?])?;
            return b
                .multiply(&[
                    ctx.construct_builtin(B::Exp, &[arg])?,
                    b.add(&[re, b.multiply(&[contour.i, im])?])?,
                ])
                .map(Some);
        }
        B::Sin => b.add(&[
            b.multiply(&[re, ctx.construct_builtin(B::Sin, &[phase])?])?,
            b.multiply(&[im, ctx.construct_builtin(B::Cos, &[phase])?])?,
        ])?,
        B::Cos => b.add(&[
            b.multiply(&[re, ctx.construct_builtin(B::Cos, &[phase])?])?,
            b.multiply(&[b.integer(-1)?, im, ctx.construct_builtin(B::Sin, &[phase])?])?,
        ])?,
        _ => return Ok(None),
    };
    b.multiply(&[ctx.construct_builtin(B::Exp, &[offset])?, value])
        .map(Some)
}

/// For a real rational R, write the coefficient of an elementary
/// primitive of R exp(i omega t) as -V'/omega + i V. Then
/// V''+omega² V=-omega R. Use a real coefficient equation rather than
/// factoring the denominator over Q(i). All finite poles of V are
/// cleared by d (V'' raises every pole's order by two).
fn fourier_boundary(
    k: &RationalField<'_, '_>,
    [a, d]: [&Q; 2],
    omega: &Rational,
) -> Result<Option<(Rational, Rational)>, Error> {
    let d1 = p::derivative(k, d)?;
    let d2 = p::derivative(k, &d1)?;
    let d_squared = p::multiply(k, d, d)?;
    // V=N/d. Clearing d³ gives d² N'' -2dd' N' +
    // (2d'²-dd''+omega²d²)N = -omega a d².
    let first = p::scale(k, &p::multiply(k, d, &d1)?, &k.integer(-2)?)?;
    let zeroth = p::add(
        k,
        &p::subtract(
            k,
            &p::scale(k, &p::multiply(k, &d1, &d1)?, &k.integer(2)?)?,
            &p::multiply(k, d, &d2)?,
        )?,
        &p::scale(k, &d_squared, &k.multiply(omega, omega)?)?,
    )?;
    let mut rem = p::scale(k, &p::multiply(k, a, &d_squared)?, &omega.negate())?;
    let mut solution = Q::zero();
    // The zeroth term has strictly larger image degree than the
    // derivative terms. The complement is therefore an exact test.
    while let Some(j) = rem
        .degree()
        .and_then(|n| n.checked_sub(zeroth.degree_or_zero()))
    {
        k.check()?;
        let q = Q::monomial(
            k,
            k.divide(&rem.leading_coefficient(k), &zeroth.leading_coefficient(k))?,
            j,
        );
        let dq = p::derivative(k, &q)?;
        let image = p::add(
            k,
            &p::multiply(k, &zeroth, &q)?,
            &p::add(
                k,
                &p::multiply(k, &first, &dq)?,
                &p::multiply(k, &d_squared, &p::derivative(k, &dq)?)?,
            )?,
        )?;
        rem = p::subtract(k, &rem, &image)?;
        solution = p::add(k, &solution, &q)?;
    }
    if !rem.is_zero() {
        return Ok(None);
    }
    // The RHS is proper, hence deg(N)<deg(d), so V and its derivative
    // tend to zero at infinity. Return the negative lower boundary.
    let d0 = d.coefficient(k, 0);
    let value = k.divide(&solution.coefficient(k, 0), &d0)?;
    let derivative = k.divide(
        &k.subtract(
            &solution.coefficient(k, 1),
            &k.multiply(&value, &d1.coefficient(k, 0))?,
        )?,
        &d0,
    )?;
    Ok(Some((k.divide(&derivative, omega)?, value.negate())))
}

pub(super) fn oscillatory(
    contour: &residues::Contour<'_, '_, '_>,
    [a, d]: [&Q; 2],
    omega: &Rational,
    phase: &Rational,
    mode: B,
) -> Result<Option<Expr>, Error> {
    let b = contour.b;
    let k = contour.k;
    if omega.is_zero() || d.degree_or_zero() <= a.degree_or_zero() {
        return Ok(None);
    }
    let origin_pole = d.coefficient(k, 0).is_zero();
    if origin_pole {
        // Reflection can carry a simple pole at the origin only for
        // the zero-phase sine. Its linear zero removes that pole on
        // either side; the even part of the reduced density is regular.
        if mode != B::Sin
            || !phase.is_zero()
            || d.coefficient(k, 1).is_zero()
            || !regular(k, &Q::new(k, d.coefficients()[1..].to_vec()), true)?
        {
            return Ok(None);
        }
    } else if !regular(k, d, false)? {
        return Ok(None);
    }
    if !origin_pole && let Some((re, im)) = fourier_boundary(k, [a, d], omega)? {
        let phase = b.rational(phase)?;
        return match mode {
            B::Exp => {
                let rot = b
                    .ctx
                    .construct_builtin(B::Exp, &[b.multiply(&[contour.i, phase])?])?;
                b.multiply(&[
                    rot,
                    b.add(&[
                        b.rational(&re)?,
                        b.multiply(&[contour.i, b.rational(&im)?])?,
                    ])?,
                ])
                .map(Some)
            }
            B::Sin | B::Cos => {
                let cos = b.ctx.construct_builtin(B::Cos, &[phase])?;
                let sin = b.ctx.construct_builtin(B::Sin, &[phase])?;
                let (u, v) = if mode == B::Cos {
                    (re, im.negate())
                } else {
                    (im, re)
                };
                b.add(&[
                    b.multiply(&[b.rational(&u)?, cos])?,
                    b.multiply(&[b.rational(&v)?, sin])?,
                ])
                .map(Some)
            }
            _ => Ok(None),
        };
    }
    if mode == B::Exp || !phase.is_zero() || !origin_pole && !regular(k, d, true)? {
        return Ok(None);
    }
    // Split the density by parity. Reflection and residues can evaluate
    // one projection; the complementary rational term sometimes has
    // an elementary primitive. Before reflecting, prove local absolute
    // convergence on both rays, including projected removability.
    let rd = reflect(k, d);
    let direct = p::multiply(k, a, &rd)?;
    let reflected = p::multiply(k, &reflect(k, a), d)?;
    let reflected = if mode == B::Sin {
        p::negate(k, &reflected)?
    } else {
        reflected
    };
    let common = p::scale(k, &p::multiply(k, d, &rd)?, &k.integer(2)?)?;
    let (opposite, od) = rational::lowest_terms(k, &p::subtract(k, &direct, &reflected)?, &common)?;
    let Some((re, im)) = fourier_boundary(k, [&opposite, &od], omega)? else {
        return Ok(None);
    };
    let endpoint = b.rational(if mode == B::Cos { &re } else { &im })?;
    let (matching, md) = rational::lowest_terms(k, &p::add(k, &direct, &reflected)?, &common)?;
    let wave = residues::Wave {
        mode,
        omega: b.rational(&omega.abs())?,
        phase: b.integer(0)?,
        root: origin_pole.then_some(Rational::ZERO),
    };
    let Some(value) = contour.semicircle(&matching, &md, Some(&wave))? else {
        return Ok(None);
    };
    let factor = if mode == B::Sin {
        omega.signum() as i64
    } else {
        1
    };
    b.add(&[
        endpoint,
        b.multiply(&[
            b.rational(&k.divide(&k.integer(factor)?, &k.integer(2)?)?)?,
            value,
        ])?,
    ])
    .map(Some)
}
