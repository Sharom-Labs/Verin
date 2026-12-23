//! Certified order derivatives on the principal Bessel sheets.

use super::{
    Complex, Ctx, Dyadic, Error, Run, Value, add, gamma_box, half, indeterminate, lower, negate,
    norm, pi_ball, power, product, quotient, real, slit_log, widened,
};
use crate::enclosure::{
    complete_gamma::digamma_box,
    hooks::exp,
    integrals::integer,
    intervals::{check, is_real, is_zero, quotient_up},
    {decode, encode, invalid, precision},
};

mod second;

#[derive(Clone, Copy)]
enum Kind {
    First(bool),
    Second(bool),
    Hankel(bool),
    Spherical(bool),
}

macro_rules! order_hooks {
    ($($name:ident: $kind:expr),+ $(,)?) => {
        $(pub(crate) fn $name(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
            evaluate(ctx, args, $kind)
        })+
    };
}

order_hooks! {
    cylindrical_j_order: Kind::First(false),
    cylindrical_i_order: Kind::First(true),
    cylindrical_y_order: Kind::Second(false),
    cylindrical_k_order: Kind::Second(true),
    hankel_first_order: Kind::Hankel(false),
    hankel_second_order: Kind::Hankel(true),
    spherical_j_order: Kind::Spherical(false),
    spherical_y_order: Kind::Spherical(true),
}

fn evaluate(ctx: &Ctx<'_>, args: &[Value], kind: Kind) -> Result<Value, Error> {
    let [p, Value::Integer(index), x, order] = args else {
        return Err(invalid(
            "expected a precision, coordinate, and two scalar boxes",
        ));
    };
    let bits = precision(Some(p))?;
    let maximum = if matches!(kind, Kind::First(_)) {
        448
    } else {
        400
    };
    if index.to_i64() != Some(2) || bits > maximum {
        return Err(indeterminate());
    }
    let x = decode(x)?;
    let nu = decode(order)?;
    for coordinate in [&x.real, &x.imaginary, &nu.real, &nu.imaginary] {
        check(coordinate)?;
    }
    let run = ctx.run();
    let w = bits + 28;
    let result = match kind {
        Kind::First(modified) => first_partial(&x, &nu, bits, modified, run)?,
        Kind::Second(modified) => second::partial(&x, &nu, bits, modified, run)?,
        Kind::Hankel(second_kind) => {
            let y = second::partial(&x, &nu, bits + 8, false, run)?;
            let iy = Complex {
                real: y.imaginary.negate(),
                imaginary: y.real,
            };
            let j = first_partial(&x, &nu, bits + 8, false, run)?;
            add(&j, &if second_kind { negate(&iy) } else { iy }, w)?
        }
        Kind::Spherical(second_kind) => {
            let h = half(&real(1))?;
            let nu = add(&nu, &h, w)?;
            let radius = quotient(&Complex::real(pi_ball(w, run)?), &add(&x, &x, w)?, w, run)?;
            let scale = power(&radius, &h, w, run)?;
            let f = if second_kind {
                second::partial(&x, &nu, bits + 8, false, run)?
            } else {
                first_partial(&x, &nu, bits + 8, false, run)?
            };
            product(&scale, &f, w, run)?
        }
    };
    Ok(encode(&result))
}

#[derive(Clone)]
struct Jet {
    value: Complex,
    slope: Complex,
}

impl Jet {
    fn zero() -> Self {
        Self {
            value: real(0),
            slope: real(0),
        }
    }

    fn include(&mut self, term: &Self, both: bool, w: u64) -> Result<(), Error> {
        if both {
            self.value = add(&self.value, &term.value, w)?;
        }
        self.slope = add(&self.slope, &term.slope, w)?;
        Ok(())
    }
}

struct Series {
    log: Complex,
    z: Complex,
    bits: u64,
    real_argument: bool,
}

impl Series {
    fn new(x: &Complex, bits: u64, modified: bool, run: &Run) -> Result<Self, Error> {
        let x = half(x)?;
        let w = bits + 20;
        let log = slit_log(&x, w, run)?;
        let z = product(&x, &x, w, run)?;
        Ok(Self {
            log,
            z: if modified { z } else { negate(&z) },
            bits,
            real_argument: is_real(&x),
        })
    }

    fn sum(&self, nu: &Complex, seed: Option<Jet>, both: bool, run: &Run) -> Result<Jet, Error> {
        let w = self.bits + 20;
        let a = add(nu, &real(1), w)?;
        let prefactor = exp(&product(nu, &self.log, w, run)?, w, run)?;
        let (mut term, mut sum, next) = if let Some(seed) = seed {
            let term = self.term(&prefactor, &seed, run)?;
            (term.clone(), term, 1)
        } else if lower(&a.real)? > Dyadic::ZERO {
            let value = quotient(&prefactor, &gamma_box(&a, w, run)?, w, run)?;
            let log_slope = add(&self.log, &negate(&digamma_box(&a, w, run)?), w)?;
            let term = Jet {
                slope: product(&value, &log_slope, w, run)?,
                value,
            };
            (term.clone(), term, 1)
        } else {
            self.reciprocal_gamma_prefix(&a, prefactor, both, run)?
        };
        let four_z = norm(&self.z)?.multiply_by_power_of_two(2)?;
        let tolerance = Dyadic::power_of_two(-(self.bits as i64) - 8);
        let real_output = self.real_argument && is_real(nu);
        for n in next..=512 {
            run.check()?;
            let shifted = add(nu, &real(n), w)?;
            let floor = lower(&shifted.real)?;
            if floor > Dyadic::ZERO && four_z <= floor.multiply(&integer(n), run)? {
                // ||1/(ν+n)||₁ <= 2/Re(ν+n). Subsequent term ratios then
                // have norm <= 1/2. For j omitted steps the derivative
                // is bounded by 2^(-j) * (||u|| + 2j*||t||/Re(ν+n)).
                let t = norm(&term.value)?;
                let weighted = quotient_up(&t.multiply_by_power_of_two(2)?, &floor, run)?;
                let error = norm(&term.slope)?.add(&weighted)?;
                if error <= tolerance && (!both || t <= tolerance) {
                    // Summing the undifferentiated geometric tail gives ||t||.
                    if both {
                        sum.value = widened(sum.value, &t, real_output)?;
                    }
                    sum.slope = widened(sum.slope, &error, real_output)?;
                    return Ok(sum);
                }
            }
            let ratio = quotient(&self.z, &product(&shifted, &real(n), w, run)?, w, run)?;
            let correction = quotient(&term.value, &shifted, w, run)?;
            term.slope = product(&ratio, &add(&term.slope, &negate(&correction), w)?, w, run)?;
            term.value = product(&ratio, &term.value, w, run)?;
            sum.include(&term, both, w)?;
        }
        Err(indeterminate())
    }

    fn term(&self, prefactor: &Complex, g: &Jet, run: &Run) -> Result<Jet, Error> {
        let w = self.bits + 20;
        let value = product(prefactor, &g.value, w, run)?;
        let slope = add(
            &product(&value, &self.log, w, run)?,
            &product(prefactor, &g.slope, w, run)?,
            w,
        )?;
        Ok(Jet { value, slope })
    }

    /// Move to a right-half-plane gamma argument, then multiply backwards
    /// through the reciprocal-gamma recurrence. This keeps its simple zeros
    /// intact and never divides by a parameter that could be zero.
    fn reciprocal_gamma_prefix(
        &self,
        a: &Complex,
        mut power: Complex,
        both: bool,
        run: &Run,
    ) -> Result<(Jet, Jet, i64), Error> {
        let w = self.bits + 20;
        let mut k = 0;
        let mut shifted = a.clone();
        while lower(&shifted.real)? <= Dyadic::ZERO {
            run.check()?;
            k += 1;
            if k > 64 {
                return Err(indeterminate());
            }
            shifted = add(a, &real(k), w)?;
        }
        let g = quotient(&real(1), &gamma_box(&shifted, w, run)?, w, run)?;
        let dg = negate(&product(&g, &digamma_box(&shifted, w, run)?, w, run)?);
        let mut reciprocal = vec![Jet {
            value: g,
            slope: dg,
        }];
        for j in (0..k).rev() {
            run.check()?;
            let prev = reciprocal.last().expect("nonempty recurrence");
            let shift = add(a, &real(j), w)?;
            reciprocal.push(Jet {
                value: product(&shift, &prev.value, w, run)?,
                slope: add(&prev.value, &product(&shift, &prev.slope, w, run)?, w)?,
            });
        }
        let (mut term, mut sum) = (Jet::zero(), Jet::zero());
        for (j, g) in reciprocal.iter().rev().enumerate() {
            run.check()?;
            if j > 0 {
                power = quotient(&product(&power, &self.z, w, run)?, &real(j as i64), w, run)?;
            }
            term = self.term(&power, g, run)?;
            sum.include(&term, both, w)?;
        }
        Ok((term, sum, k + 1))
    }
}

fn first_partial(
    x: &Complex,
    nu: &Complex,
    bits: u64,
    modified: bool,
    run: &Run,
) -> Result<Complex, Error> {
    if is_zero(&x.real) && is_zero(&x.imaginary) && lower(&nu.real)? > Dyadic::ZERO {
        return Ok(real(0));
    }
    Ok(Series::new(x, bits, modified, run)?
        .sum(nu, None, false, run)?
        .slope)
}
