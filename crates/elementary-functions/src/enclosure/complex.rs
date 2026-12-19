//! Complex boxes (a real ball and an imaginary ball) and the functions on
//! them, from the real enclosures. A box with an exact zero imaginary part
//! is real and takes the real path, so real results stay tight.

use std::cell::RefCell;
use std::cmp::Ordering;

use verin_arithmetic::{ArithmeticError, Ball};
use verin_execution::Run;
use verin_kernel::{Error, ErrorKind};

use super::balls::{one, scale, zero};
use super::constants::pi_ball as pi;
use super::exponential::{euler, exponential};
use super::inverse_tangent::inverse_tangent;
use super::logarithm::logarithm;
use super::trigonometric::sine_cosine;

/// Every `a + b i` with `a` in `real` and `b` in `imaginary`.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Complex {
    pub(crate) real: Ball,
    pub(crate) imaginary: Ball,
}

impl Complex {
    pub(crate) fn real(real: Ball) -> Complex {
        Complex {
            real,
            imaginary: zero(),
        }
    }

    fn is_real(&self) -> bool {
        self.imaginary.is_exact() && self.imaginary.midpoint().is_zero()
    }
}

pub(crate) fn exp(z: &Complex, precision: u64, run: &Run) -> Result<Complex, Error> {
    if let Some((even, odd)) = super::short_series::pair(&z.real, precision, false, run)? {
        let magnitude = even.add(&odd, precision + 8)?;
        if z.is_real() {
            return Ok(Complex::real(magnitude));
        }
        let (sine, cosine) = match super::short_series::pair(&z.imaginary, precision, true, run)? {
            Some((cosine, sine)) => (sine, cosine),
            None => sine_cosine(&z.imaginary, precision, run)?,
        };
        return Ok(Complex {
            real: magnitude.multiply(&cosine, precision, run)?,
            imaginary: magnitude.multiply(&sine, precision, run)?,
        });
    }
    if precision >= super::fast_exponential::THRESHOLD {
        return Ok(fast_exp_box(z, precision, run)?);
    }
    exp_box(z, precision, run).map_err(Error::from)
}

fn exp_box(z: &Complex, precision: u64, run: &Run) -> Result<Complex, ArithmeticError> {
    let magnitude = exponential(&z.real, precision, run)?;
    if z.is_real() {
        return Ok(Complex::real(magnitude));
    }
    let (sine, cosine) = sine_cosine(&z.imaginary, precision, run)?;
    Ok(Complex {
        real: magnitude.multiply(&cosine, precision, run)?,
        imaginary: magnitude.multiply(&sine, precision, run)?,
    })
}

/// `(cosh b, sinh b)`, with `e^-b = 1 / e^b`.
fn hyperbolic(b: &Ball, precision: u64, run: &Run) -> Result<(Ball, Ball), ArithmeticError> {
    let up = exponential(b, precision, run)?;
    let down = one().divide(&up, precision + 8, run)?;
    Ok((
        scale(&up.add(&down, precision)?, -1)?,
        scale(&up.subtract(&down, precision)?, -1)?,
    ))
}

/// A box, a precision, and its `(sin, cos)`.
type SineCosine = (Complex, u64, Complex, Complex);

thread_local! {
    /// The latest `(sin z, cos z)` of this thread: callers ask for `sin z`
    /// and `cos z` (or `tan z`) of the same box in turn, and each needs both.
    static LATEST_SINE_COSINE: RefCell<Option<SineCosine>> = const { RefCell::new(None) };
}

/// `(sin z, cos z)`, reusing this thread's latest result for the same box
/// and precision (a pure function, so the reuse is exact).
pub(crate) fn sine_and_cosine(
    z: &Complex,
    precision: u64,
    run: &Run,
) -> Result<(Complex, Complex), Error> {
    let latest = LATEST_SINE_COSINE.with_borrow(|latest| match latest {
        Some((box_, bits, sine, cosine)) if bits == &precision && box_ == z => {
            Some((sine.clone(), cosine.clone()))
        }
        _ => None,
    });
    if let Some(result) = latest {
        return Ok(result);
    }
    let (sine, cosine) = select_sine_and_cosine(z, precision, run)?;
    LATEST_SINE_COSINE.set(Some((z.clone(), precision, sine.clone(), cosine.clone())));
    Ok((sine, cosine))
}

/// `(sin z, cos z)`: `sin(a + bi) = sin a cosh b + i cos a sinh b`,
/// `cos(a + bi) = cos a cosh b - i sin a sinh b`.
fn compute_sine_and_cosine(
    z: &Complex,
    precision: u64,
    run: &Run,
) -> Result<(Complex, Complex), ArithmeticError> {
    let (sine, cosine) = sine_cosine(&z.real, precision, run)?;
    if z.is_real() {
        return Ok((Complex::real(sine), Complex::real(cosine)));
    }
    let (cosh, sinh) = hyperbolic(&z.imaginary, precision, run)?;
    Ok((
        Complex {
            real: sine.multiply(&cosh, precision, run)?,
            imaginary: cosine.multiply(&sinh, precision, run)?,
        },
        Complex {
            real: cosine.multiply(&cosh, precision, run)?,
            imaginary: sine.multiply(&sinh, precision, run)?.negate(),
        },
    ))
}

fn tangent_undefined() -> Error {
    Error::new(
        ErrorKind::Undefined { condition: None },
        "tan is undefined where cos is zero",
    )
}

fn undecided(error: ArithmeticError) -> Error {
    match error {
        ArithmeticError::DivisionByZero => tangent_undefined(),
        other => Error::from(other),
    }
}

/// `sin z / cos z`; a cosine box containing zero cannot be decided.
pub(crate) fn tan(z: &Complex, precision: u64, run: &Run) -> Result<Complex, Error> {
    let (sine, cosine) = sine_and_cosine(z, precision, run)?;
    if z.is_real() {
        let quotient = sine
            .real
            .divide(&cosine.real, precision, run)
            .map_err(undecided)?;
        return Ok(Complex::real(quotient));
    }
    // (p + qi)/(r + si) = ((pr + qs) + (qr - ps) i) / (r² + s²).
    let (p, q, r, s) = (sine.real, sine.imaginary, cosine.real, cosine.imaginary);
    let norm = r
        .multiply(&r, precision, run)?
        .add(&s.multiply(&s, precision, run)?, precision)?;
    let real = p
        .multiply(&r, precision, run)?
        .add(&q.multiply(&s, precision, run)?, precision)?;
    let imaginary = q
        .multiply(&r, precision, run)?
        .subtract(&p.multiply(&s, precision, run)?, precision)?;
    Ok(Complex {
        real: real.divide(&norm, precision, run).map_err(undecided)?,
        imaginary: imaginary.divide(&norm, precision, run).map_err(undecided)?,
    })
}

fn logarithm_undefined() -> Error {
    Error::new(
        ErrorKind::Undefined { condition: None },
        "log is undefined at zero",
    )
}

/// The principal logarithm: `log |z| + i arg z` with `-π < arg z ≤ π`.
pub(crate) fn log(z: &Complex, precision: u64, run: &Run) -> Result<Complex, Error> {
    if z.is_real() && super::exponential::exact_zero(&z.real) {
        return Err(logarithm_undefined());
    }
    if precision >= super::fast_logarithm::THRESHOLD {
        return Ok(fast_log_box(z, precision, run)?);
    }
    log_box(z, precision, run).map_err(Error::from)
}

fn norm_square(z: &Complex, precision: u64, run: &Run) -> Result<Ball, ArithmeticError> {
    z.real.multiply(&z.real, precision, run)?.add(
        &z.imaginary.multiply(&z.imaginary, precision, run)?,
        precision,
    )
}

fn log_box(z: &Complex, precision: u64, run: &Run) -> Result<Complex, ArithmeticError> {
    if z.is_real() {
        return match z.real.compare(&zero()) {
            Some(Ordering::Greater) => Ok(Complex::real(logarithm(&z.real, precision, run)?)),
            // On the cut the argument is +π.
            Some(Ordering::Less) => Ok(Complex {
                real: logarithm(&z.real.negate(), precision, run)?,
                imaginary: pi(precision, run)?,
            }),
            _ => Err(ArithmeticError::NotDetermined),
        };
    }
    let norm = norm_square(z, precision, run)?;
    Ok(Complex {
        real: scale(&logarithm(&norm, precision, run)?, -1)?,
        imaginary: argument(&z.real, &z.imaginary, precision, run)?,
    })
}

fn half_pi(precision: u64, run: &Run) -> Result<Ball, ArithmeticError> {
    scale(&pi(precision, run)?, -1)
}

/// `arg(a + bi)` where it is continuous on the whole box, including the
/// cut itself approached from above (`b ≥ 0`, `a < 0`, value up to `π`).
fn argument(a: &Ball, b: &Ball, precision: u64, run: &Run) -> Result<Ball, ArithmeticError> {
    let real_sign = a.compare(&zero());
    if matches!(real_sign, Some(Ordering::Greater)) {
        return inverse_tangent(&b.divide(a, precision, run)?, precision, run);
    }
    match b.compare(&zero()) {
        Some(Ordering::Greater) => {
            let angle = inverse_tangent(&a.divide(b, precision, run)?, precision, run)?;
            half_pi(precision, run)?.subtract(&angle, precision)
        }
        Some(Ordering::Less) => {
            let angle = inverse_tangent(&a.divide(b, precision, run)?, precision, run)?;
            half_pi(precision, run)?
                .negate()
                .subtract(&angle, precision)
        }
        _ => {
            if matches!(real_sign, Some(Ordering::Less)) && b.enclosure().0.signum() >= 0 {
                let angle = inverse_tangent(&b.divide(a, precision, run)?, precision, run)?;
                return pi(precision, run)?.add(&angle, precision);
            }
            // The box touches zero or crosses the cut.
            Err(ArithmeticError::NotDetermined)
        }
    }
}

pub(crate) fn constant_pi(precision: u64, run: &Run) -> Result<Complex, Error> {
    Ok(Complex::real(pi(precision, run)?))
}

/// `I`, exactly `0 + 1i`.
pub(crate) fn constant_imaginary_unit(_precision: u64, _run: &Run) -> Result<Complex, Error> {
    Ok(Complex {
        real: zero(),
        imaginary: one(),
    })
}

pub(crate) fn constant_euler(precision: u64, run: &Run) -> Result<Complex, Error> {
    let value = if precision + super::balls::GUARD <= super::seeded_constants::SCALE {
        super::seeded_constants::euler(precision, run)?
    } else if precision >= super::fast_constants::THRESHOLD {
        super::fast_constants::euler(precision, run)?
    } else {
        euler(precision, run)?
    };
    Ok(Complex::real(value))
}

// Keep the extracted enclosure implementation above separate from this
// runtime choice of a high-precision numerical kernel.
fn select_sine_and_cosine(
    z: &Complex,
    precision: u64,
    run: &Run,
) -> Result<(Complex, Complex), ArithmeticError> {
    if let Some(pair) = super::short_series::complex_pair(z, precision, true, run)? {
        return Ok(pair);
    }
    if precision < super::fast_exponential::THRESHOLD {
        return compute_sine_and_cosine(z, precision, run);
    }
    let (sine, cosine) = super::fast_trigonometric::evaluate(&z.real, precision, run)?;
    if z.is_real() {
        return Ok((Complex::real(sine), Complex::real(cosine)));
    }
    let (sinh, cosh) = super::fast_hyperbolic::real_pair(&z.imaginary, precision, run)?;
    Ok((
        Complex {
            real: sine.multiply(&cosh, precision, run)?,
            imaginary: cosine.multiply(&sinh, precision, run)?,
        },
        Complex {
            real: cosine.multiply(&cosh, precision, run)?,
            imaginary: sine.multiply(&sinh, precision, run)?.negate(),
        },
    ))
}

/// Runtime-only composition: keep `exp_box` and its scalar kernels as the
/// extraction targets without adding a high-precision branch to the model.
fn fast_exp_box(z: &Complex, precision: u64, run: &Run) -> Result<Complex, ArithmeticError> {
    let magnitude = super::fast_exponential::evaluate(&z.real, precision, run)?;
    if z.is_real() {
        return Ok(Complex::real(magnitude));
    }
    let (sine, cosine) = super::fast_trigonometric::evaluate(&z.imaginary, precision, run)?;
    Ok(Complex {
        real: magnitude.multiply(&cosine, precision, run)?,
        imaginary: magnitude.multiply(&sine, precision, run)?,
    })
}

fn fast_log_box(z: &Complex, precision: u64, run: &Run) -> Result<Complex, ArithmeticError> {
    use super::fast_logarithm::positive;
    if z.is_real() {
        return match z.real.compare(&zero()) {
            Some(Ordering::Greater) => Ok(Complex::real(positive(&z.real, precision, run)?)),
            Some(Ordering::Less) => Ok(Complex {
                real: positive(&z.real.negate(), precision, run)?,
                imaginary: pi(precision, run)?,
            }),
            _ => Err(ArithmeticError::NotDetermined),
        };
    }
    Ok(Complex {
        real: scale(
            &positive(&norm_square(z, precision, run)?, precision, run)?,
            -1,
        )?,
        imaginary: super::fast_atan::angle(&z.imaginary, &z.real, precision, run)?,
    })
}
