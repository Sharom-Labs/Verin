//! Geometric majorants for the defining hypergeometric and Appell series.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic};
use verin_execution::Run;
use verin_kernel::Error;

use super::{
    balls::exact,
    complex::Complex,
    gamma::{add, negate, power, quotient, real, scaled, small_integer, widened},
    integrals::{integer, norm, product, undefined},
    intervals::{check, is_real, lower, negative, positive, quotient_up, upper},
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
    if is_real(z)
        && lower(&z.real)? >= Dyadic::power_of_two(-3)
        && radius < Dyadic::ONE
        && matches!(a, [a1, a2] if small_integer(a1) == Some(1) && small_integer(a2) == Some(1))
        && matches!(b, [b1] if small_integer(b1) == Some(2))
    {
        // ₂F₁(1,1;2;z) = −log(1−z)/z. Retain the series around
        // zero, where this quotient may lose precision or be unresolved.
        let complement = add(&real(1), &negate(z), w)?;
        let value = super::hooks::log(&complement, w, run)?;
        return quotient(&negate(&value), z, w, run);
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
            if is_real(u) {
                let factor = u.real.add(&exact(integer(k)), w)?;
                term = scaled(&term, &factor, w, run)?;
            } else {
                term = product(&term, &add(u, &real(k), w)?, w, run)?;
            }
        }
        if let [l] = b
            && is_real(l)
        {
            // In particular ₂F₁ needs just one real division per
            // component, not a division for the parameter and the index.
            let denominator =
                l.real
                    .add(&exact(integer(k)), w)?
                    .multiply(&exact(integer(k + 1)), w, run)?;
            term = quotient(&term, &Complex::real(denominator), w, run)?;
        } else {
            for l in b {
                term = quotient(&term, &add(l, &real(k), w)?, w, run)?;
            }
            term = quotient(&term, &real(k + 1), w, run)?;
        }
        // A geometric bound cannot be smaller than its first term.
        if term_count.is_none()
            && k > 0
            && let size = norm(&term)?
            && size <= abs_tol
            && let Some(gap) = gap(&z_bound, &numerators, &denominators, k, w, run)?
        {
            let radius = quotient_up(&size, &gap, run)?;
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

/// Pfaff's ₂F₁ transformation on the principal slit plane. The
/// winding-free factor uses Log(1−z); transformed boxes are admitted
/// only when the defining Gauss series can certify every omitted term.
fn pfaff(
    z: &Complex,
    upper: &[Complex],
    lower: &[Complex],
    bits: u64,
    run: &Run,
) -> Result<Option<Complex>, Error> {
    let ([a, b], [c]) = (upper, lower) else {
        return Ok(None);
    };
    if bits > 480
        || norm(z)? < Dyadic::ONE
        || [a, b]
            .into_iter()
            .any(|u| small_integer(u).is_some_and(|n| n <= 0))
    {
        return Ok(None);
    }
    for value in [z, a, b, c] {
        check_box(value)?;
    }
    check_lower(c, None)?;
    let w = bits + 16;
    let complement = add(&real(1), &negate(z), w)?;
    if !slit_box(&complement)? {
        return Ok(None);
    }
    let mapped = quotient(&negate(z), &complement, w, run)?;
    if norm(&mapped)? >= Dyadic::ONE {
        return Ok(None);
    }
    let transformed = pfq(
        &mapped,
        &[a.clone(), add(c, &negate(b), w)?],
        lower,
        bits + 4,
        run,
    )?;
    Ok(Some(product(
        &power(&complement, &negate(a), w, run)?,
        &transformed,
        w,
        run,
    )?))
}

fn slit_box(w: &Complex) -> Result<bool, Error> {
    Ok(positive(&w.real)? || positive(&w.imaginary)? || negative(&w.imaginary)?)
}

/// Euler transformation of the bivariate series. Both changes of
/// coordinate must fit the bidisk, and neither can touch its source cut.
fn appell_euler(
    [x, y]: [&Complex; 2],
    [a, b1, b2, c]: [&Complex; 4],
    bits: u64,
    run: &Run,
) -> Result<Option<Complex>, Error> {
    let terminating = |b| small_integer(b).is_some_and(|n| n <= 0);
    if norm(x)?.max(norm(y)?) < Dyadic::ONE
        || bits > 480
        || terminating(a)
        || (terminating(b1) && terminating(b2))
    {
        return Ok(None);
    }
    for value in [x, y, a, b1, b2, c] {
        check_box(value)?;
    }
    check_lower(c, None)?;
    let w = bits + 16;
    let px = add(&real(1), &negate(x), w)?;
    let py = add(&real(1), &negate(y), w)?;
    if !slit_box(&px)? || !slit_box(&py)? {
        return Ok(None);
    }
    let u = quotient(&negate(x), &px, w, run)?;
    let v = quotient(&negate(y), &py, w, run)?;
    if norm(&u)?.max(norm(&v)?) >= Dyadic::ONE {
        return Ok(None);
    }
    let transformed = appell(
        [&u, &v],
        [&add(c, &negate(a), w)?, b1, b2, c],
        bits + 4,
        run,
    )?;
    let factor = product(
        &power(&px, &negate(b1), w, run)?,
        &power(&py, &negate(b2), w, run)?,
        w,
        run,
    )?;
    Ok(Some(product(&factor, &transformed, w, run)?))
}

/// When only one variable terminates, sum its finite polynomial with
/// Gauss coefficients in the other variable. A large terminated argument
/// does not constrain convergence in the other argument.
fn appell_terminating_axis(
    [x, y]: [&Complex; 2],
    [a, b, c]: [&Complex; 3],
    order: i64,
    bits: u64,
    run: &Run,
) -> Result<Complex, Error> {
    let w = bits + 16;
    let mut factor = real(1);
    let mut result = real(0);
    for k in 0..=order {
        run.check()?;
        let shifted_a = add(a, &real(k), w)?;
        let shifted_c = add(c, &real(k), w)?;
        let upper = [shifted_a.clone(), b.clone()];
        let lower = std::slice::from_ref(&shifted_c);
        let gauss = match pfaff(y, &upper, lower, w, run)? {
            Some(value) => value,
            None => pfq(y, &upper, lower, w, run)?,
        };
        result = add(&result, &product(&factor, &gauss, w, run)?, w)?;
        if k < order {
            let q = quotient(&shifted_a, &shifted_c, w, run)?;
            let ratio = quotient(
                &product(&q, &real(k - order), w, run)?,
                &real(k + 1),
                w,
                run,
            )?;
            factor = product(&product(&factor, &ratio, w, run)?, x, w, run)?;
        }
    }
    Ok(result)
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
        for (outer, inner, outer_b, inner_b) in [(x, y, b1, b2), (y, x, b2, b1)] {
            if let Some(n @ -64..=0) = small_integer(outer_b) {
                return appell_terminating_axis([outer, inner], [a, inner_b, c], -n, bits, run);
            }
        }
        return Err(ArithmeticError::NotDetermined.into());
    }
    if r < Dyadic::ONE
        && a == c
        && a.real.is_exact()
        && a.imaginary.is_exact()
        && termination.is_none()
    {
        // Once (a)_n/(c)_n cancels, the defining series separates.
        // Equal rounded parameter boxes do not prove equal values.
        let px = add(&real(1), &negate(x), w)?;
        let py = add(&real(1), &negate(y), w)?;
        return product(
            &power(&px, &negate(b1), w, run)?,
            &power(&py, &negate(b2), w, run)?,
            w,
            run,
        );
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
    // S(t)=(1−xt)^(-b1)(1−yt)^(-b2) generates the unweighted shells.
    // Its logarithmic derivative gives a two-term recurrence instead
    // of convolving both power series at every total degree.
    let x_plus_y = add(x, y, w)?;
    let xy = product(x, y, w, run)?;
    let first = add(&product(b1, x, w, run)?, &product(b2, y, w, run)?, w)?;
    let bsum = add(b1, b2, w)?;
    let mut previous_shell = real(0);
    let mut shell = real(1);
    let mut ratio_ac = real(1);
    let mut shell_majorant = exact(Dyadic::ONE);
    let mut sum = real(1);
    for n in 1..=384_i64 {
        run.check()?;
        if termination.is_some_and(|j| n > j) {
            return Ok(sum);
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
        if termination.is_none()
            && integer(n) > c_bound
            && let first = upper(&shell_majorant.multiply(&exact(norm(&ratio_ac)?), w, run)?)?
            && first <= tolerance
        {
            let q = r
                .multiply(&exact(integer(n).add(&a_bound)?), w, run)?
                .divide(&exact(integer(n).subtract(&c_bound)?), w, run)?
                .multiply(&exact(integer(n + 2 * m)), w, run)?
                .divide(&exact(integer(n + 1)), w, run)?;
            let q = upper(&q)?;
            if q < Dyadic::ONE {
                let radius = quotient_up(&first, &Dyadic::ONE.subtract(&q)?, run)?;
                if radius <= tolerance {
                    return widened(sum, &radius, real_inputs);
                }
            }
        }
        // Multiplying S' by (1−xt)(1−yt) and comparing terms yields
        // n*s_n = [b1*x+b2*y+(n−1)(x+y)]s_{n−1}
        //         −(b1+b2+n−2)xy*s_{n−2}.
        let step = add(&first, &product(&real(n - 1), &x_plus_y, w, run)?, w)?;
        let cancel = product(&add(&bsum, &real(n - 2), w)?, &xy, w, run)?;
        let next = quotient(
            &add(
                &product(&step, &shell, w, run)?,
                &negate(&product(&cancel, &previous_shell, w, run)?),
                w,
            )?,
            &real(n),
            w,
            run,
        )?;
        previous_shell = shell;
        shell = next;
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
    let value = match pfaff(&z, &a, &b, bits, ctx.run())? {
        Some(value) => value,
        None => pfq(&z, &a, &b, bits, ctx.run())?,
    };
    Ok(encode(&value))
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
    let value = match appell_euler([&x, &y], [&a, b1, b2, &c], bits, ctx.run())? {
        Some(value) => value,
        None => appell([&x, &y], [&a, b1, b2, &c], bits, ctx.run())?,
    };
    Ok(encode(&value))
}
