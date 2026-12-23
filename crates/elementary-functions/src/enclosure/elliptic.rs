//! Certified Taylor enclosures for elliptic integrals away from their cuts.

use verin_arithmetic::{ArithmeticError, Dyadic};
use verin_execution::Run;
use verin_kernel::{Error, ErrorKind};

use super::{
    balls::{exact, scale},
    complex::{self, Complex},
    constants::pi_ball,
    gamma::{add, negate, power, real, scaled, widened},
    integrals::{integer, norm, product},
    intervals::{
        is_exactly, is_real, lower, magnitude, negative, positive, quotient_up, root, upper,
    },
};

mod complex_agm;
mod moment_coefficients;
mod real_pair;

#[derive(Clone, Copy)]
pub(super) enum Kind {
    First,
    Second,
    Third,
}

struct Factor {
    base: Complex,
    /// Coefficients of (1 - base t)^(-half_exponent/2).
    half_exponent: i64,
    coefficients: Vec<Complex>,
}

impl Factor {
    fn new(base: Complex, half_exponent: i64) -> Self {
        Self {
            base,
            half_exponent,
            coefficients: vec![real(1)],
        }
    }

    fn extend(&mut self, j: i64, w: u64, run: &Run) -> Result<(), Error> {
        let ratio = exact(integer(2 * j - 2 + self.half_exponent)).divide(
            &exact(integer(2 * j)),
            w,
            run,
        )?;
        let previous = &self.coefficients[j as usize - 1];
        let next = scaled(&product(previous, &self.base, w, run)?, &ratio, w, run)?;
        self.coefficients.push(next);
        Ok(())
    }
}

pub(super) fn enclose(
    kind: Kind,
    phi: Option<&Complex>,
    m: &Complex,
    characteristic: Option<&Complex>,
    bits: u64,
    run: &Run,
) -> Result<Complex, Error> {
    if bits > 512 {
        return Err(ArithmeticError::NotDetermined.into());
    }
    if phi.is_none() && is_real(m) && is_exactly(&m.real, 1) {
        return match kind {
            Kind::First | Kind::Third => Err(super::integrals::undefined(
                "this complete elliptic integral diverges at parameter one",
            )),
            Kind::Second => Ok(real(1)),
        };
    }
    if phi.is_none() && characteristic.is_some_and(|n| is_real(n) && is_exactly(&n.real, 1)) {
        return Err(super::integrals::undefined(
            "the complete third-kind integral is singular at characteristic one",
        ));
    }
    let w = bits + 36;
    if phi.is_none()
        && let Some(n) = characteristic
        && is_real(m)
        && is_exactly(&m.real, 0)
    {
        // With m=0, substituting tan(θ) gives π/(2√(1−n)) on the
        // principal characteristic slit, by continuation from n<1.
        let d = add(&real(1), &negate(n), w)?;
        let half_pi = scale(&pi_ball(w, run)?, -1)?;
        if is_real(&d) && positive(&d.real)? {
            return Ok(Complex::real(half_pi.divide(
                &root(&d.real, w, run)?,
                w,
                run,
            )?));
        }
        if positive(&d.real)? || positive(&d.imaginary)? || negative(&d.imaginary)? {
            let exponent = Complex::real(scale(&exact(Dyadic::ONE), -1)?.negate());
            return scaled(&power(&d, &exponent, w, run)?, &half_pi, w, run);
        }
        return Err(ArithmeticError::NotDetermined.into());
    }
    if phi.is_none() && characteristic.is_none() && is_real(m) && upper(&m.real)? <= integer(-1) {
        // Reverse θ on [0, π/2] to turn sin² into cos². Factoring
        // 1 - m from the radicand sends m to m/(m - 1) in (0, 1).
        let one = exact(Dyadic::ONE);
        let delta = one.subtract(&m.real, w)?;
        let shifted = Complex::real(m.real.negate().divide(&delta, w, run)?);
        let value = enclose(kind, None, &shifted, None, bits, run)?;
        let factor = root(&delta, w, run)?;
        let factor = match kind {
            Kind::First | Kind::Third => one.divide(&factor, w, run)?,
            Kind::Second => factor,
        };
        return scaled(&value, &factor, w, run);
    }
    if let Some(phi) = phi {
        if is_real(phi) && magnitude(&phi.real)? >= Dyadic::ONE {
            match real_amplitude(kind, phi, m, characteristic, bits, run) {
                Ok(Some(value)) => return Ok(value),
                Ok(None) => {}
                Err(error) if matches!(error.kind, ErrorKind::PrecisionNotReached) => {}
                Err(error) => return Err(error),
            }
        }
    } else if characteristic.is_none() && is_real(m) && upper(&m.real)? < Dyadic::ONE {
        match complete_agm(kind, &m.real, bits, run) {
            Ok(value) => return Ok(value),
            Err(error) if matches!(error.kind, ErrorKind::PrecisionNotReached) => {}
            Err(error) => return Err(error),
        }
    } else if characteristic.is_none() && !is_real(m) {
        match complex_agm::enclose(kind, m, bits, run) {
            Ok(value) => return Ok(value),
            Err(error) if matches!(error.kind, ErrorKind::PrecisionNotReached) => {}
            Err(error) => return Err(error),
        }
    }
    central(kind, phi, m, characteristic, bits, run)
}

fn central(
    kind: Kind,
    phi: Option<&Complex>,
    m: &Complex,
    characteristic: Option<&Complex>,
    bits: u64,
    run: &Run,
) -> Result<Complex, Error> {
    central_moments(kind, phi, m, characteristic, None, bits, run)
}

#[derive(Clone, Copy)]
enum ThirdPartial {
    Characteristic,
    Parameter,
}

fn central_moments(
    kind: Kind,
    phi: Option<&Complex>,
    m: &Complex,
    characteristic: Option<&Complex>,
    partial: Option<ThirdPartial>,
    bits: u64,
    run: &Run,
) -> Result<Complex, Error> {
    let w = bits + 36;
    let half_pi = scale(&pi_ball(w, run)?, -1)?;
    let real_inputs = is_real(m) && phi.is_none_or(is_real) && characteristic.is_none_or(is_real);
    let exp = match (kind, partial) {
        (_, Some(ThirdPartial::Parameter)) => 3,
        (Kind::Second, _) => -1,
        _ => 1,
    };
    let n_exp = if matches!(partial, Some(ThirdPartial::Characteristic)) {
        4
    } else {
        2
    };
    let offset = i64::from(partial.is_some());
    let mut factors = Vec::with_capacity(3);
    // Each partial contributes one extra sine square. The parameter
    // partial also contributes 1/2 from the inverse square root.
    let initial_moment = if phi.is_some() && partial.is_some() {
        exact(Dyadic::ONE).divide(&exact(integer(3)), w, run)?
    } else {
        exact(Dyadic::power_of_two(-offset))
    };
    let mut moment = initial_moment.clone();
    let prefactor = if let Some(phi) = phi {
        // The inverse of sin on the central strip uses its principal root.
        if magnitude(&phi.real)? >= lower(&half_pi)? {
            return Err(ArithmeticError::NotDetermined.into());
        }
        let (sin, _) = complex::sine_and_cosine(phi, w, run)?;
        let s2 = product(&sin, &sin, w, run)?;
        factors.push(Factor::new(product(m, &s2, w, run)?, exp));
        factors.push(Factor::new(s2.clone(), 1));
        if let Some(n) = characteristic {
            factors.push(Factor::new(product(n, &s2, w, run)?, n_exp));
        }
        if partial.is_some() {
            product(&sin, &s2, w, run)?
        } else {
            sin
        }
    } else {
        factors.push(Factor::new(m.clone(), exp));
        if let Some(n) = characteristic {
            factors.push(Factor::new(n.clone(), n_exp));
        }
        Complex::real(half_pi)
    };
    let prefactor = if matches!(partial, Some(ThirdPartial::Parameter)) {
        scaled(&prefactor, &exact(Dyadic::power_of_two(-1)), w, run)?
    } else {
        prefactor
    };
    let q = factors
        .iter()
        .map(|f| norm(&f.base))
        .collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .max()
        .unwrap_or(Dyadic::ZERO);
    if q >= Dyadic::ONE {
        return Err(ArithmeticError::NotDetermined.into());
    }
    if real_inputs
        && phi.is_some()
        && characteristic.is_none()
        && q <= Dyadic::power_of_two(-1)
        && bits <= 256
    {
        return real_pair::enclose(&factors, &prefactor.real, q, bits, w, run);
    }
    let q = exact(q);
    let prefactor_bound = exact(norm(&prefactor)?);
    let d: i64 = factors
        .iter()
        .map(|f| if f.half_exponent > 2 { 2 } else { 1 })
        .sum();
    let tolerance = Dyadic::power_of_two(-(bits as i64 + 8));
    let mut sum = Complex::real(initial_moment);
    let mut power = exact(Dyadic::ONE);
    let mut combinations = exact(Dyadic::ONE);
    let mut pair = vec![real(1)];
    let mut recurrence = partial
        .map(|_| moment_coefficients::MomentCoefficients::new(&factors, w, run))
        .transpose()?;
    for j in 1..=384_i64 {
        run.check()?;
        power = power.multiply(&q, w, run)?;
        combinations = combinations
            .multiply(&exact(integer(j + d - 1)), w, run)?
            .divide(&exact(integer(j)), w, run)?;
        // Each factor is majorized by (1-qt)^(-1) or (1-qt)^(-2),
        // according to its exponent. Their product gives the coefficient
        // bound C(j+d-1,d-1) q^j, since the moments are at most one.
        // Subsequent majorant terms have ratios <= q (j+d)/(j+1).
        let ratio =
            q.multiply(&exact(integer(j + d)), w, run)?
                .divide(&exact(integer(j + 1)), w, run)?;
        let ratio = upper(&ratio)?;
        if ratio < Dyadic::ONE {
            let first = upper(&power.multiply(&combinations, w, run)?.multiply(
                &prefactor_bound,
                w,
                run,
            )?)?;
            let radius = quotient_up(&first, &Dyadic::ONE.subtract(&ratio)?, run)?;
            if radius <= tolerance {
                return widened(product(&sum, &prefactor, w, run)?, &radius, real_inputs);
            }
        }
        let degree = j + offset;
        if phi.is_some() {
            moment = exact(Dyadic::ONE).divide(&exact(integer(2 * degree + 1)), w, run)?;
        } else {
            // Normalized sine moments on [0,π/2].
            moment = moment
                .multiply(&exact(integer(2 * degree - 1)), w, run)?
                .divide(&exact(integer(2 * degree)), w, run)?;
        }
        let coefficient = if let Some(recurrence) = &mut recurrence {
            recurrence.next(w, run)?
        } else {
            for f in &mut factors {
                f.extend(j, w, run)?;
            }
            let j = j as usize;
            match factors.as_slice() {
                [a] => a.coefficients[j].clone(),
                [a, b] => convolve(&a.coefficients, &b.coefficients, j, w, run)?,
                [a, b, c] => {
                    pair.push(convolve(&a.coefficients, &b.coefficients, j, w, run)?);
                    convolve(&pair, &c.coefficients, j, w, run)?
                }
                _ => unreachable!("there are one to three elliptic factors"),
            }
        };
        sum = add(&sum, &scaled(&coefficient, &moment, w, run)?, w)?;
    }
    Err(ArithmeticError::NotDetermined.into())
}

/// Real complete K and E from the arithmetic–geometric mean, for m<1.
/// The geometric iterate bounds the mean below, the arithmetic iterate
/// above. For E, include the positive correction tail instead of treating
/// a fixed-length sum as the value.
fn complete_agm(
    kind: Kind,
    m: &verin_arithmetic::Ball,
    bits: u64,
    run: &Run,
) -> Result<Complex, Error> {
    let w = bits + 36;
    let one = exact(Dyadic::ONE);
    let mut a = one.clone();
    let mut b = root(&one.subtract(m, w)?, w, run)?;
    if upper(m)? <= Dyadic::ZERO {
        std::mem::swap(&mut a, &mut b);
    }
    let mut factor = one.subtract(&scale(m, -1)?, w)?;
    let second = matches!(kind, Kind::Second);
    for j in 0..24 {
        run.check()?;
        let c = scale(&a.subtract(&b, w)?, -1)?;
        if magnitude(&c)? <= lower(&a)?.multiply_by_power_of_two(-(bits as i64) - 12)? {
            let lo = lower(&a)?.min(lower(&b)?);
            let hi = upper(&a)?.max(upper(&b)?);
            let mean = super::intervals::hull(&exact(lo), &exact(hi))?;
            let k = scale(&pi_ball(w, run)?, -1)?.divide(&mean, w, run)?;
            if !second {
                return Ok(Complex::real(k));
            }
            // c_next = c²/(2(a_next+b_next)) ≤ |c|/2, so the
            // successive weighted squares decrease by at least half.
            let error = upper(&scale(&super::intervals::square(&c, w, run)?, j + 1)?)?;
            let factor = super::balls::widen(factor, &error)?;
            return Ok(Complex::real(k.multiply(&factor, w, run)?));
        }
        if second {
            factor = factor.subtract(&scale(&super::intervals::square(&c, w, run)?, j)?, w)?;
        }
        let next_a = scale(&a.add(&b, w)?, -1)?;
        b = root(&a.multiply(&b, w, run)?, w, run)?;
        a = next_a;
    }
    Err(ArithmeticError::NotDetermined.into())
}

/// Reduce a real amplitude by quadrants when both real integrands are
/// regular on all of ℝ. The floating calculation only chooses a candidate;
/// the residual bound is checked using the original outward-rounded balls.
fn real_amplitude(
    kind: Kind,
    phi: &Complex,
    m: &Complex,
    characteristic: Option<&Complex>,
    bits: u64,
    run: &Run,
) -> Result<Option<Complex>, Error> {
    if !is_real(phi)
        || !is_real(m)
        || upper(&m.real)? >= Dyadic::ONE
        || super::balls::top(phi.real.midpoint()) > 40
    {
        return Ok(None);
    }
    if let Some(n) = characteristic
        && (!is_real(n) || upper(&n.real)? >= Dyadic::ONE)
    {
        return Ok(None);
    }
    let q = (super::fixed::approximate(phi.real.midpoint()) / std::f64::consts::FRAC_PI_2).round()
        as i64;
    if q == 0 {
        return Ok(None);
    }
    let w = bits + 78;
    let quadrant = exact(integer(q));
    let half_pi = scale(&pi_ball(w + 42, run)?, -1)?;
    let r = phi
        .real
        .subtract(&quadrant.multiply(&half_pi, w, run)?, w)?;
    if magnitude(&r)? >= Dyadic::ONE {
        return Ok(None);
    }
    let r = Complex::real(r);
    let value = enclose(kind, None, m, characteristic, bits, run)?;
    let correction = if q % 2 == 0 {
        central(kind, Some(&r), m, characteristic, bits, run)?
    } else {
        let one = exact(Dyadic::ONE);
        let d = one.subtract(&m.real, w)?;
        let m = Complex::real(m.real.negate().divide(&d, w, run)?);
        let s = root(&d, w, run)?;
        let mut factor = if matches!(kind, Kind::Second) {
            s
        } else {
            one.divide(&s, w, run)?
        };
        let n = match characteristic {
            Some(n) => {
                let d = one.subtract(&n.real, w)?;
                factor = factor.divide(&d, w, run)?;
                Some(Complex::real(n.real.negate().divide(&d, w, run)?))
            }
            None => None,
        };
        scaled(
            &central(kind, Some(&r), &m, n.as_ref(), bits, run)?,
            &factor,
            w,
            run,
        )?
    };
    add(&scaled(&value, &quadrant, w, run)?, &correction, w).map(Some)
}

fn convolve(a: &[Complex], b: &[Complex], j: usize, w: u64, run: &Run) -> Result<Complex, Error> {
    let mut sum = real(0);
    for (a, b) in a[..=j].iter().zip(b[..=j].iter().rev()) {
        run.check()?;
        sum = add(&sum, &product(a, b, w, run)?, w)?;
    }
    Ok(sum)
}

use super::{decode, encode, invalid, precision};
use verin_kernel::{Ctx, Value};

pub(crate) fn elliptic_integral_first_kind(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    from_arguments(ctx, args, Kind::First)
}

pub(crate) fn elliptic_integral_second_kind(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    from_arguments(ctx, args, Kind::Second)
}

pub(crate) fn elliptic_integral_third_kind(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    from_arguments(ctx, args, Kind::Third)
}

pub(crate) fn elliptic_third_partial(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let bits = precision(args.first())?;
    let (phi, n, m, index) = match args {
        [_, Value::Integer(index), n, m] => (None, decode(n)?, decode(m)?, index.to_i64()),
        [_, Value::Integer(index), phi, n, m] => (
            Some(decode(phi)?),
            decode(n)?,
            decode(m)?,
            index.to_i64().and_then(|i| i.checked_sub(1)),
        ),
        _ => {
            return Err(invalid(
                "expected precision, coordinate, and elliptic arguments",
            ));
        }
    };
    let partial = match index {
        Some(1) => ThirdPartial::Characteristic,
        Some(2) => ThirdPartial::Parameter,
        _ => return Err(ArithmeticError::NotDetermined.into()),
    };
    if bits > 512 {
        return Err(ArithmeticError::NotDetermined.into());
    }
    for arg in phi.iter().chain([&n, &m]) {
        super::intervals::check(&arg.real)?;
        super::intervals::check(&arg.imaginary)?;
    }
    Ok(encode(&central_moments(
        Kind::Third,
        phi.as_ref(),
        &m,
        Some(&n),
        Some(partial),
        bits,
        ctx.run(),
    )?))
}

fn from_arguments(ctx: &Ctx<'_>, args: &[Value], kind: Kind) -> Result<Value, Error> {
    let bits = precision(args.first())?;
    let (phi, n, m) = match (kind, args) {
        (Kind::Third, [_, n, m]) => (None, Some(decode(n)?), decode(m)?),
        (Kind::Third, [_, phi, n, m]) => (Some(decode(phi)?), Some(decode(n)?), decode(m)?),
        (Kind::First | Kind::Second, [_, m]) => (None, None, decode(m)?),
        (Kind::First | Kind::Second, [_, phi, m]) => (Some(decode(phi)?), None, decode(m)?),
        _ => {
            return Err(invalid(
                "expected the precision, parameter, and optional amplitude",
            ));
        }
    };
    for arg in phi.iter().chain(n.iter()).chain(std::iter::once(&m)) {
        super::intervals::check(&arg.real)?;
        super::intervals::check(&arg.imaginary)?;
    }
    Ok(encode(&enclose(
        kind,
        phi.as_ref(),
        &m,
        n.as_ref(),
        bits,
        ctx.run(),
    )?))
}
