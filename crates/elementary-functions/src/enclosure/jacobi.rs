//! Real branch of the Jacobi elliptic functions by descending Landen steps.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic};
use verin_execution::Run;
use verin_kernel::{Ctx, Error, Value};

use super::{
    balls::{exact, scale, widen},
    complex::{self, Complex, sine_and_cosine},
    gamma::binary,
    intervals::{is_exactly, is_real, lower, magnitude, root, upper},
    inverse_trigonometric::arcsin_real,
};

#[derive(Clone, Copy)]
enum Kind {
    Sn,
    Cn,
    Dn,
    Am,
}

fn value(kind: Kind, x: &Complex, m: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    if bits > 448
        || !is_real(x)
        || !is_real(m)
        || lower(&m.real)? < Dyadic::ZERO
        || upper(&m.real)? > Dyadic::ONE
    {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let w = bits + 36;
    let one = exact(Dyadic::ONE);
    if is_exactly(&x.real, 0) {
        return Ok(if matches!(kind, Kind::Sn | Kind::Am) {
            x.clone()
        } else {
            Complex::real(one)
        });
    }
    if is_exactly(&m.real, 1) {
        let p = complex::exp(x, w, run)?.real;
        let q = one.divide(&p, w, run)?;
        let sum = p.add(&q, w)?;
        let value = if matches!(kind, Kind::Cn | Kind::Dn) {
            scale(&one, 1)?.divide(&sum, w, run)?
        } else {
            let t = p.subtract(&q, w)?.divide(&sum, w, run)?;
            if matches!(kind, Kind::Am) {
                arcsin_real(&t, w, run)?
            } else {
                t
            }
        };
        return Ok(Complex::real(value));
    }
    let phi = if is_exactly(&m.real, 0) {
        x.real.clone()
    } else {
        amplitude(&x.real, &m.real, w, run)?
    };
    if matches!(kind, Kind::Am) {
        return Ok(Complex::real(phi));
    }
    let (s, c) = sine_and_cosine(&Complex::real(phi), w, run)?;
    match kind {
        Kind::Sn => Ok(s),
        Kind::Cn => Ok(c),
        Kind::Dn => {
            let s2 = s.real.multiply(&s.real, w, run)?;
            Ok(Complex::real(root(
                &one.subtract(&m.real.multiply(&s2, w, run)?, w)?,
                w,
                run,
            )?))
        }
        Kind::Am => unreachable!(),
    }
}

fn amplitude(x: &Ball, m: &Ball, w: u64, run: &Run) -> Result<Ball, Error> {
    let mut a = exact(Dyadic::ONE);
    let mut b = root(&a.subtract(m, w)?, w, run)?;
    let mut k = Vec::new();
    let threshold = Dyadic::power_of_two(-(w as i64) + 8);
    for j in 1..=18 {
        run.check()?;
        let next_a = scale(&a.add(&b, w)?, -1)?;
        let next_b = root(&a.multiply(&b, w, run)?, w, run)?;
        let ratio = scale(&a.subtract(&b, w)?, -1)?.divide(&next_a, w, run)?;
        k.push(ratio);
        a = next_a;
        b = next_b;
        let u = scale(&x.multiply(&a, w, run)?, j)?;
        let r = magnitude(k.last().expect("one ratio just inserted"))?;
        let error = upper(&exact(magnitude(&u)?).multiply(
            &exact(r.clone()).multiply(&exact(r), w, run)?,
            w,
            run,
        )?)?;
        if error <= threshold {
            let mut phi = widen(u, &error)?;
            while let Some(ratio) = k.pop() {
                run.check()?;
                let (s, _) = sine_and_cosine(&Complex::real(phi.clone()), w, run)?;
                let offset = arcsin_real(&ratio.multiply(&s.real, w, run)?, w, run)?;
                phi = scale(&phi.add(&offset, w)?, -1)?;
            }
            return Ok(phi);
        }
    }
    Err(ArithmeticError::NotDetermined.into())
}

pub(crate) fn jacobi_sn(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, |x, m, bits, run| {
        value(Kind::Sn, x, m, bits, run)
    })
}

pub(crate) fn jacobi_cn(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, |x, m, bits, run| {
        value(Kind::Cn, x, m, bits, run)
    })
}

pub(crate) fn jacobi_dn(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, |x, m, bits, run| {
        value(Kind::Dn, x, m, bits, run)
    })
}

pub(crate) fn jacobi_amplitude(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, |x, m, bits, run| {
        value(Kind::Am, x, m, bits, run)
    })
}
