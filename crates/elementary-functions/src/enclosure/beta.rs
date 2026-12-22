//! Beta functions by the gamma quotient and the bounded Gauss series.

use verin_arithmetic::{ArithmeticError, Dyadic};
use verin_execution::Run;
use verin_kernel::{Ctx, Error, Value};

use super::{
    complete_gamma::gamma_box,
    complex::Complex,
    gamma::{add, binary, negate, power, quotient, real, small_integer},
    hypergeometric::pfq,
    integrals::{norm, product, undefined},
    intervals::{check, is_real, lower, negative, positive, upper},
    {decode, encode, invalid, precision},
};

fn pole(z: &Complex) -> bool {
    let m = z.real.midpoint();
    is_real(z) && z.real.is_exact() && m.signum() <= 0 && m.exponent() >= 0
}

fn complete(a: &Complex, b: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    if bits > 480 {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let w = bits + 24;
    let s = add(a, b, w)?;
    if pole(a) || pole(b) {
        return if pole(&s) {
            Err(ArithmeticError::NotDetermined.into())
        } else {
            Err(undefined("a beta numerator parameter is at a gamma pole"))
        };
    }
    if pole(&s) {
        // An uncertain box in a numerator parameter could still contain a
        // pole. Check the factors before certifying the reciprocal zero.
        gamma_box(a, w, run)?;
        gamma_box(b, w, run)?;
        return Ok(real(0));
    }
    for (a, b) in [(a, b), (b, a)] {
        if small_integer(b) == Some(1) && is_real(a) && lower(&a.real)? > Dyadic::ZERO {
            return quotient(&real(1), a, w, run);
        }
    }
    let numerator = product(&gamma_box(a, w, run)?, &gamma_box(b, w, run)?, w, run)?;
    quotient(&numerator, &gamma_box(&s, w, run)?, w, run)
}

fn central(x: &Complex, a: &Complex, b: &Complex, w: u64, run: &Run) -> Result<Complex, Error> {
    if small_integer(x) == Some(0) {
        return Ok(real(0));
    }
    let f = pfq(
        x,
        &[a.clone(), add(&real(1), &negate(b), w)?],
        &[add(a, &real(1), w)?],
        w,
        run,
    )?;
    quotient(&product(&power(x, a, w, run)?, &f, w, run)?, a, w, run)
}

/// The principal continuation uses the Gauss expansion in the disk at
/// zero, or its reflected disk at one when both endpoint integrals converge.
/// The cuts of x and 1-x have to be excluded independently before applying
/// the connection; an ambiguous box isn't replaced by a real convention.
fn complex_incomplete(
    x: &Complex,
    a: &Complex,
    b: &Complex,
    bits: u64,
    regularized: bool,
    run: &Run,
) -> Result<Complex, Error> {
    let w = bits + 24;
    let b_right = positive(&b.real)?;
    if !positive(&a.real)? || (regularized && !b_right) {
        return Err(ArithmeticError::NotDetermined.into());
    }
    if small_integer(x) == Some(0) {
        return Ok(real(0));
    }
    if small_integer(x) == Some(1) && b_right {
        return if regularized {
            Ok(real(1))
        } else {
            complete(a, b, w, run)
        };
    }
    let reflected = add(&real(1), &negate(x), w)?;
    let certified_slit = |z: &Complex| -> Result<bool, Error> {
        Ok(positive(&z.real)? || positive(&z.imaginary)? || negative(&z.imaginary)?)
    };
    if !certified_slit(x)? || !certified_slit(&reflected)? {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let (r, s) = (norm(x)?, norm(&reflected)?);
    let complement = b_right && s < Dyadic::ONE && s < r;
    if !complement && r >= Dyadic::ONE {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let total = if complement || regularized {
        Some(complete(a, b, w, run)?)
    } else {
        None
    };
    let mut part = if complement {
        central(&reflected, b, a, w, run)?
    } else {
        central(x, a, b, w, run)?
    };
    if regularized {
        part = quotient(&part, total.as_ref().expect("normalizing beta"), w, run)?;
    }
    if complement {
        let whole = if regularized {
            real(1)
        } else {
            total.expect("complement total")
        };
        part = add(&whole, &negate(&part), w)?;
    }
    Ok(part)
}

fn incomplete(ctx: &Ctx<'_>, args: &[Value], regularized: bool) -> Result<Value, Error> {
    let [p, x, a, b] = args else {
        return Err(invalid("expected the precision, argument and two shapes"));
    };
    let bits = precision(Some(p))?;
    let x = decode(x)?;
    let a = decode(a)?;
    let b = decode(b)?;
    for z in [&x, &a, &b] {
        check(&z.real)?;
        check(&z.imaginary)?;
    }
    if bits > 450 {
        return Err(ArithmeticError::NotDetermined.into());
    }
    if [&x, &a, &b].iter().any(|z| !is_real(z)) {
        return Ok(encode(&complex_incomplete(
            &x,
            &a,
            &b,
            bits,
            regularized,
            ctx.run(),
        )?));
    }
    if lower(&a.real)? <= Dyadic::ZERO
        || lower(&b.real)? <= Dyadic::ZERO
        || lower(&x.real)? < Dyadic::ZERO
        || upper(&x.real)? > Dyadic::ONE
    {
        return Err(ArithmeticError::NotDetermined.into());
    }
    if small_integer(&x) == Some(0) {
        return Ok(encode(&real(0)));
    }
    if regularized && small_integer(&x) == Some(1) {
        return Ok(encode(&real(1)));
    }
    let w = bits + 24;
    let run = ctx.run();
    let half = Dyadic::power_of_two(-1);
    let complement = lower(&x.real)? > half;
    let scale = if regularized || complement {
        Some(complete(&a, &b, w, run)?)
    } else {
        None
    };
    let mut value = if complement {
        central(&add(&real(1), &negate(&x), w)?, &b, &a, w, run)?
    } else {
        central(&x, &a, &b, w, run)?
    };
    if regularized {
        value = quotient(&value, scale.as_ref().expect("regularized"), w, run)?;
    }
    if complement {
        let total = if regularized {
            real(1)
        } else {
            scale.expect("complement")
        };
        value = add(&total, &negate(&value), w)?;
    }
    Ok(encode(&value))
}

pub(crate) fn beta_function(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, complete)
}

pub(crate) fn beta_incomplete(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    incomplete(ctx, args, false)
}

pub(crate) fn beta_incomplete_regularized(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    incomplete(ctx, args, true)
}
