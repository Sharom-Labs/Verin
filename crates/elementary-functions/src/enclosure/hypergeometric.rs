//! Geometric majorants for the defining hypergeometric and Appell series.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic};
use verin_execution::Run;
use verin_kernel::Error;

use super::{
    balls::exact,
    complex::Complex,
    gamma::{add, quotient, real, small_integer, widened},
    integrals::{integer, norm, product, undefined},
    intervals::{check, is_real, positive, quotient_up, upper},
};

fn real_parameters(parameters: &[Complex]) -> bool {
    parameters.iter().all(is_real)
}

fn check_box(value: &Complex) -> Result<(), Error> {
    check(&value.real)?;
    check(&value.imaginary)?;
    Ok(())
}

fn check_lower(value: &Complex, termination: Option<i64>) -> Result<(), Error> {
    if let Some(n) = small_integer(value)
        && n <= 0
        && termination.is_none_or(|degree| degree > -n)
    {
        return Err(undefined(
            "a lower parameter is singular before the series terminates",
        ));
    }
    Ok(())
}

pub(super) fn pfq(
    z: &Complex,
    a: &[Complex],
    b: &[Complex],
    bits: u64,
    run: &Run,
) -> Result<Complex, Error> {
    let term_count = a
        .iter()
        .filter_map(small_integer)
        .filter(|&n| n <= 0)
        .map(|n| -n)
        .min();
    for value in std::iter::once(z).chain(a).chain(b) {
        check_box(value)?;
    }
    for value in b {
        check_lower(value, term_count)?;
    }
    if bits > 512 || a.len().max(b.len()) > 32 || (a.len() > b.len() + 1 && term_count.is_none()) {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let w = bits + 40;
    let abs_tol = Dyadic::power_of_two(-(bits as i64 + 8));
    let radius = norm(z)?;
    if term_count.is_none() && a.len() == b.len() + 1 && radius >= Dyadic::ONE {
        // The uniform ratio bound cannot get below this radius. In
        // particular, do not sum a long divergent series on the cut.
        return Err(ArithmeticError::NotDetermined.into());
    }
    let z_bound = exact(radius);
    let numerators = a.iter().map(norm).collect::<Result<Vec<_>, _>>()?;
    let denominators = b.iter().map(norm).collect::<Result<Vec<_>, _>>()?;
    let real_inputs = is_real(z) && real_parameters(a) && real_parameters(b);
    let mut sum = real(1);
    let mut term = real(1);
    // The current term is indexed by k. Use a k-independent ratio bound for
    // the remaining terms by bounding factors 1 +/- |a_i|/k separately.
    for k in 0..2048 {
        run.check()?;
        if term_count == Some(k) {
            return Ok(sum);
        }
        term = product(&term, z, w, run)?;
        for u in a {
            term = product(&term, &add(u, &real(k), w)?, w, run)?;
        }
        for l in b {
            term = quotient(&term, &add(l, &real(k), w)?, w, run)?;
        }
        term = quotient(&term, &real(k + 1), w, run)?;
        if term_count.is_none()
            && k > 0
            && let Some(gap) = gap(&z_bound, &numerators, &denominators, k, w, run)?
        {
            let radius = quotient_up(&norm(&term)?, &gap, run)?;
            if radius <= abs_tol {
                return widened(sum, &radius, real_inputs);
            }
        }
        sum = add(&sum, &term, w)?;
    }
    Err(ArithmeticError::NotDetermined.into())
}

/// A lower bound on one minus a uniform upper bound on the ratio
/// `|z| ∏(j+|a|)/(j ∏(j-|b|))` for j>=k. After factoring powers of j,
/// every remaining quotient is nonincreasing, as is the residual power.
fn gap(
    z: &Ball,
    a: &[Dyadic],
    b: &[Dyadic],
    k: i64,
    w: u64,
    run: &Run,
) -> Result<Option<Dyadic>, Error> {
    let degree = b.len() + 1 - a.len();
    let n = integer(k);
    let inverse = exact(Dyadic::ONE).divide(&exact(n.clone()), w, run)?;
    let one = exact(Dyadic::ONE);
    let mut q = z.clone();
    for _ in 0..degree {
        q = q.multiply(&inverse, w, run)?;
    }
    for a in a {
        let factor = one.add(&exact(a.clone()).multiply(&inverse, w, run)?, w)?;
        q = q.multiply(&factor, w, run)?;
    }
    for b in b {
        let factor = one.subtract(&exact(b.clone()).multiply(&inverse, w, run)?, w)?;
        if !positive(&factor)? {
            return Ok(None);
        }
        q = q.divide(&factor, w, run)?;
    }
    let bound = upper(&q)?;
    if bound >= Dyadic::ONE {
        return Ok(None);
    }
    Ok(Some(Dyadic::ONE.subtract(&bound)?))
}

pub(super) fn appell(
    [x, y]: [&Complex; 2],
    [a, b1, b2, c]: [&Complex; 4],
    bits: u64,
    run: &Run,
) -> Result<Complex, Error> {
    if bits > 512 {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let w = bits + 44;
    let a_termination = small_integer(a).filter(|&n| n <= 0).map(|n| -n);
    let b_termination = small_integer(b1)
        .zip(small_integer(b2))
        .filter(|&(m, n)| m <= 0 && n <= 0)
        .map(|(m, n)| -(m + n));
    let termination = a_termination.into_iter().chain(b_termination).min();
    for value in [x, y, a, b1, b2, c] {
        check_box(value)?;
    }
    check_lower(c, termination)?;
    let r = norm(x)?.max(norm(y)?);
    if r >= Dyadic::ONE && termination.is_none() {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let r = exact(r);
    let real_inputs = [x, y, a, b1, b2, c].iter().all(|v| is_real(v));
    let tolerance = Dyadic::power_of_two(-(bits as i64 + 10));
    let a_bound = norm(a)?;
    let c_bound = norm(c)?;
    let b_bound = norm(b1)?.max(norm(b2)?);
    let Some(m) = (1..=64).find(|&n| b_bound <= integer(n)) else {
        return Err(ArithmeticError::NotDetermined.into());
    };
    let mut coeff_x = vec![real(1)];
    let mut coeff_y = vec![real(1)];
    let mut ratio_ac = real(1);
    let mut shell_majorant = exact(Dyadic::ONE);
    let mut sum = real(1);
    for n in 1..=384_i64 {
        run.check()?;
        if termination.is_some_and(|j| n > j) {
            return Ok(sum);
        }
        for (coefficients, b, z) in [(&mut coeff_x, b1, x), (&mut coeff_y, b2, y)] {
            let ratio = quotient(&add(b, &real(n - 1), w)?, &real(n), w, run)?;
            let next = product(
                &product(&coefficients[n as usize - 1], &ratio, w, run)?,
                z,
                w,
                run,
            )?;
            coefficients.push(next);
        }
        ratio_ac = product(
            &ratio_ac,
            &quotient(&add(a, &real(n - 1), w)?, &add(c, &real(n - 1), w)?, w, run)?,
            w,
            run,
        )?;
        shell_majorant = shell_majorant
            .multiply(&r, w, run)?
            .multiply(&exact(integer(n - 1 + 2 * m)), w, run)?
            .divide(&exact(integer(n)), w, run)?;
        // Vandermonde's convolution gives a coefficient majorant
        // |(a)_n/(c)_n| (2M)_n ρ^n / n!, where M >= |b_i| and ρ >= |x|, |y|.
        // Beyond this degree, each adjacent majorant ratio is at most
        // ρ (n+|a|)/(n-|c|) (n+2M)/(n+1), a decreasing bound in n.
        if termination.is_none() && integer(n) > c_bound {
            let q = r
                .multiply(&exact(integer(n).add(&a_bound)?), w, run)?
                .divide(&exact(integer(n).subtract(&c_bound)?), w, run)?
                .multiply(&exact(integer(n + 2 * m)), w, run)?
                .divide(&exact(integer(n + 1)), w, run)?;
            let q = upper(&q)?;
            if q < Dyadic::ONE {
                let first = upper(&shell_majorant.multiply(&exact(norm(&ratio_ac)?), w, run)?)?;
                let radius = quotient_up(&first, &Dyadic::ONE.subtract(&q)?, run)?;
                if radius <= tolerance {
                    return widened(sum, &radius, real_inputs);
                }
            }
        }
        let mut shell = real(0);
        for (left, right) in coeff_x.iter().zip(coeff_y.iter().rev()) {
            run.check()?;
            shell = add(&shell, &product(left, right, w, run)?, w)?;
        }
        sum = add(&sum, &product(&shell, &ratio_ac, w, run)?, w)?;
    }
    Err(ArithmeticError::NotDetermined.into())
}

use super::{decode, encode, invalid, precision};
use verin_kernel::{Ctx, Value};

fn parameters(arg: &Value) -> Result<Vec<Complex>, Error> {
    let Value::List(parts) = arg else {
        return Err(invalid("expected a tuple of parameters"));
    };
    if parts.len() > 32 {
        return Err(ArithmeticError::NotDetermined.into());
    }
    parts.iter().map(decode).collect()
}

pub(crate) fn hypergeometric(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [p, z, a, b] = args else {
        return Err(invalid(
            "expected a precision, an argument and two parameter lists",
        ));
    };
    let bits = precision(Some(p))?;
    let (z, a, b) = (decode(z)?, parameters(a)?, parameters(b)?);
    Ok(encode(&pfq(&z, &a, &b, bits, ctx.run())?))
}

pub(crate) fn appell_f1(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [p, x, y, a, bs, c] = args else {
        return Err(invalid("expected precision and the five Appell arguments"));
    };
    let bits = precision(Some(p))?;
    let (x, y, a, c) = (decode(x)?, decode(y)?, decode(a)?, decode(c)?);
    let bs = parameters(bs)?;
    let [b1, b2] = bs.as_slice() else {
        return Err(invalid("expected two upper per-variable parameters"));
    };
    Ok(encode(&appell(
        [&x, &y],
        [&a, b1, b2, &c],
        bits,
        ctx.run(),
    )?))
}
