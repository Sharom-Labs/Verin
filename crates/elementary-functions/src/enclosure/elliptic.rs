//! Certified Taylor enclosures for elliptic integrals away from their cuts.

use verin_arithmetic::{ArithmeticError, Dyadic};
use verin_execution::Run;
use verin_kernel::Error;

use super::{
    balls::{exact, scale},
    complex::{self, Complex},
    constants::pi_ball,
    gamma::{add, real, scaled, widened},
    integrals::{integer, norm, product},
    intervals::{is_exactly, is_real, lower, magnitude, quotient_up, root, upper},
};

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
    let half_pi = scale(&pi_ball(w, run)?, -1)?;
    let real_inputs = is_real(m) && phi.is_none_or(is_real) && characteristic.is_none_or(is_real);
    let exp = if matches!(kind, Kind::Second) { -1 } else { 1 };
    let mut factors = Vec::with_capacity(3);
    let mut moment = exact(Dyadic::ONE);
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
            factors.push(Factor::new(product(n, &s2, w, run)?, 2));
        }
        sin
    } else {
        factors.push(Factor::new(m.clone(), exp));
        if let Some(n) = characteristic {
            factors.push(Factor::new(n.clone(), 2));
        }
        Complex::real(half_pi)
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
    let q = exact(q);
    let prefactor_bound = exact(norm(&prefactor)?);
    let d = factors.len() as i64;
    let tolerance = Dyadic::power_of_two(-(bits as i64 + 8));
    let mut sum = real(1);
    let mut power = exact(Dyadic::ONE);
    let mut combinations = exact(Dyadic::ONE);
    let mut pair = vec![real(1)];
    for j in 1..=384_i64 {
        run.check()?;
        power = power.multiply(&q, w, run)?;
        combinations = combinations
            .multiply(&exact(integer(j + d - 1)), w, run)?
            .divide(&exact(integer(j)), w, run)?;
        // Each binomial coefficient has modulus at most one. Thus the
        // absolute coefficient sum at degree j is <= C(j+d-1,d-1) q^j.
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
        for f in &mut factors {
            f.extend(j, w, run)?;
        }
        if phi.is_some() {
            // The integrals of t^(2j) over [0,1] are 1/(2j+1).
            moment = exact(Dyadic::ONE).divide(&exact(integer(2 * j + 1)), w, run)?;
        } else {
            // Normalized sine moments on [0,π/2].
            moment = moment
                .multiply(&exact(integer(2 * j - 1)), w, run)?
                .divide(&exact(integer(2 * j)), w, run)?;
        }
        let j = j as usize;
        let coefficient = match factors.as_slice() {
            [a] => a.coefficients[j].clone(),
            [a, b] => convolve(&a.coefficients, &b.coefficients, j, w, run)?,
            [a, b, c] => {
                pair.push(convolve(&a.coefficients, &b.coefficients, j, w, run)?);
                convolve(&pair, &c.coefficients, j, w, run)?
            }
            _ => unreachable!("there are one to three elliptic factors"),
        };
        sum = add(&sum, &scaled(&coefficient, &moment, w, run)?, w)?;
    }
    Err(ArithmeticError::NotDetermined.into())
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
