//! Complex boxes (a real ball and an imaginary ball) and the functions on
//! them, from the real enclosures. A box with an exact zero imaginary part
//! is real and takes the real path, so real results stay tight.

use std::cell::RefCell;
use std::cmp::Ordering;

use cedar_arithmetic::{ArithmeticError, Ball};
use cedar_execution::Run;
use cedar_kernel::{Error, ErrorKind};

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
    let (sine, cosine) = compute_sine_and_cosine(z, precision, run)?;
    LATEST_SINE_COSINE.set(Some((z.clone(), precision, sine.clone(), cosine.clone())));
    Ok((sine, cosine))
}

/// `(sin z, cos z)`: `sin(a + bi) = sin a cosh b + i cos a sinh b`,
/// `cos(a + bi) = cos a cosh b - i sin a sinh b`.
fn compute_sine_and_cosine(
    z: &Complex,
    precision: u64,
    run: &Run,
) -> Result<(Complex, Complex), Error> {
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
    if z.is_real() {
        if z.real.is_exact() && z.real.midpoint().is_zero() {
            return Err(logarithm_undefined());
        }
        return match z.real.compare(&zero()) {
            Some(Ordering::Greater) => Ok(Complex::real(logarithm(&z.real, precision, run)?)),
            // On the cut the argument is +π.
            Some(Ordering::Less) => Ok(Complex {
                real: logarithm(&z.real.negate(), precision, run)?,
                imaginary: pi(precision, run)?,
            }),
            _ => Err(Error::from(ArithmeticError::NotDetermined)),
        };
    }
    let norm = z.real.multiply(&z.real, precision, run)?.add(
        &z.imaginary.multiply(&z.imaginary, precision, run)?,
        precision,
    )?;
    Ok(Complex {
        real: scale(&logarithm(&norm, precision, run)?, -1)?,
        imaginary: argument(&z.real, &z.imaginary, precision, run)?,
    })
}

/// `arg(a + bi)` where it is continuous on the whole box, including the
/// cut itself approached from above (`b ≥ 0`, `a < 0`, value up to `π`).
fn argument(a: &Ball, b: &Ball, precision: u64, run: &Run) -> Result<Ball, Error> {
    let sign = |x: &Ball| x.compare(&zero());
    let half_pi = || -> Result<Ball, ArithmeticError> { scale(&pi(precision, run)?, -1) };
    if sign(a) == Some(Ordering::Greater) {
        return Ok(inverse_tangent(
            &b.divide(a, precision, run)?,
            precision,
            run,
        )?);
    }
    if sign(b) == Some(Ordering::Greater) {
        let angle = inverse_tangent(&a.divide(b, precision, run)?, precision, run)?;
        return Ok(half_pi()?.subtract(&angle, precision)?);
    }
    if sign(b) == Some(Ordering::Less) {
        let angle = inverse_tangent(&a.divide(b, precision, run)?, precision, run)?;
        return Ok(half_pi()?.negate().subtract(&angle, precision)?);
    }
    let (lower, _) = b.enclosure();
    if sign(a) == Some(Ordering::Less) && lower.signum() >= 0 {
        let angle = inverse_tangent(&b.divide(a, precision, run)?, precision, run)?;
        return Ok(pi(precision, run)?.add(&angle, precision)?);
    }
    // The box touches zero or crosses the cut.
    Err(Error::from(ArithmeticError::NotDetermined))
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
    Ok(Complex::real(euler(precision, run)?))
}
