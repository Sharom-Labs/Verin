//! Python numbers compare by exact value; expression pairs still compare by
//! structure. Use the same explicit value classification for numeric hashes.

use pyo3::prelude::*;
use pyo3::sync::PyOnceLock;
use pyo3::types::{PyComplex, PyFloat};
use verin::{BuiltinFunction as F, Ctx, Dyadic, Error, Expr, Integer, NodeView, Rational, Truth};

use crate::conversion::{self, Argument};

pub(crate) enum HostNumber {
    Ratio(Integer, Integer),
    Rectangular(f64, f64),
}

impl HostNumber {
    pub(crate) fn read(object: &Bound<'_, PyAny>) -> PyResult<Option<Self>> {
        Ok(if let Some(integer) = conversion::python_integer(object)? {
            Some(Self::Ratio(integer, Integer::ONE))
        } else if let Ok(real) = object.cast::<PyFloat>() {
            Some(Self::Rectangular(real.value(), 0.0))
        } else if let Ok(value) = object.cast::<PyComplex>() {
            let (real, imaginary) = (value.real(), value.imag());
            (real.is_finite() && imaginary.is_finite())
                .then_some(Self::Rectangular(real, imaginary))
        } else if let Some(Argument::Fraction(numerator, denominator)) =
            conversion::fraction(object)?
        {
            Some(Self::Ratio(numerator, denominator))
        } else {
            None
        })
    }

    fn exact(self, ctx: &Ctx<'_>) -> Result<Option<Number>, Error> {
        Ok(match self {
            Self::Ratio(n, d) if d == Integer::ONE => Some(Number::Real(Rational::from_integer(n))),
            Self::Ratio(n, d) => Some(Number::Real(Rational::new(n, d, ctx.run())?)),
            Self::Rectangular(real, _) if real.is_nan() => None,
            Self::Rectangular(real, _) if real.is_infinite() => {
                Some(Number::Infinity(real.is_sign_negative()))
            }
            Self::Rectangular(real, 0.0) => Some(Number::Rounded(finite_binary64(real)?)),
            Self::Rectangular(real, imaginary) => Some(Number::Gaussian(
                finite_binary64(real)?.to_rational(),
                finite_binary64(imaginary)?.to_rational(),
            )),
        })
    }
}

/// The exact bits, including subnormals. The input is finite.
fn finite_binary64(value: f64) -> Result<Dyadic, Error> {
    let bits = value.to_bits();
    let exponent = ((bits >> 52) & 0x7ff) as i64;
    let fraction = bits & ((1 << 52) - 1);
    let (mantissa, power) = if exponent == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1 << 52), exponent - 1075)
    };
    let mantissa = mantissa as i64 * if value.is_sign_negative() { -1 } else { 1 };
    Dyadic::from_parts(Integer::from_i64(mantissa), power).map_err(Error::from)
}

pub(crate) enum Number {
    Real(Rational),
    Rounded(Dyadic),
    Gaussian(Rational, Rational),
    Infinity(bool),
    ComplexInfinity,
}

impl Number {
    pub(crate) fn read(ctx: &Ctx<'_>, value: Expr) -> Result<Option<Self>, Error> {
        Ok(match ctx.view(value)? {
            NodeView::Integer(n) => Some(Self::Real(Rational::from_integer(n.clone()))),
            NodeView::Rational(q) => Some(Self::Real(q.clone())),
            NodeView::Call {
                function,
                arguments: [],
            } if function == F::Infinity.id() => Some(Self::Infinity(false)),
            NodeView::Call {
                function,
                arguments: [],
            } if function == F::NegativeInfinity.id() => Some(Self::Infinity(true)),
            NodeView::Call {
                function,
                arguments: [],
            } if function == F::ComplexInfinity.id() => Some(Self::ComplexInfinity),
            NodeView::Call { .. } => {
                if let Some(value) = verin::float_dyadic(ctx, value)? {
                    Some(Self::Rounded(value))
                } else {
                    verin::gaussian_parts(ctx, value)?.map(|(re, im)| Self::Gaussian(re, im))
                }
            }
            _ => None,
        })
    }

    fn equal(&self, other: &Self) -> Result<bool, Error> {
        use Number::*;
        Ok(match (self, other) {
            (Real(a), Real(b)) => a == b,
            (Rounded(a), Rounded(b)) => a == b,
            (Real(a), Rounded(b)) | (Rounded(b), Real(a)) => {
                let denominator = Dyadic::from_integer(a.denominator());
                denominator.mantissa() == &Integer::ONE
                    && Dyadic::from_parts(a.numerator().clone(), -denominator.exponent())? == *b
            }
            (Gaussian(a, b), Gaussian(c, d)) => a == c && b == d,
            (Infinity(a), Infinity(b)) => a == b,
            _ => false,
        })
    }

    pub(crate) fn hash(&self, py: Python<'_>) -> PyResult<Option<isize>> {
        Ok(Some(match self {
            Self::Real(q) => rational_hash(py, q)?,
            Self::Rounded(value) => dyadic_hash(py, value)?,
            Self::Gaussian(real, imaginary) => {
                let factor = hash_constants(py)?.1;
                rational_hash(py, real)?
                    .wrapping_add(factor.wrapping_mul(rational_hash(py, imaginary)?))
            }
            Self::Infinity(negative) => PyFloat::new(
                py,
                if *negative {
                    f64::NEG_INFINITY
                } else {
                    f64::INFINITY
                },
            )
            .hash()?,
            Self::ComplexInfinity => return Ok(None),
        }))
    }
}

pub(crate) fn compare(ctx: &Ctx<'_>, expr: Expr, host: HostNumber) -> Result<Option<bool>, Error> {
    let Some(host) = host.exact(ctx)? else {
        return Ok(Some(false));
    };
    if let Some(value) = Number::read(ctx, expr)? {
        return value.equal(&host).map(Some);
    }
    if matches!(ctx.view(expr)?, NodeView::Guarded { .. }) {
        return Ok(None);
    }
    let facts = ctx.facts(expr)?;
    if facts.domain.shape.is_some() {
        return Ok(Some(false));
    }
    let right = match host {
        Number::Real(q) => ctx.rational(q)?,
        // A host float has a bounded binary exponent, so widening here is safe.
        Number::Rounded(value) => ctx.rational(value.to_rational())?,
        Number::Gaussian(re, im) => verin::gaussian_number(ctx, &re, &im)?,
        Number::Infinity(_) => return Ok(facts.is_finite_scalar().then_some(false)),
        Number::ComplexInfinity => unreachable!("not a host value"),
    };
    let condition = ctx.construct_builtin(F::NotEqual, &[expr, right])?;
    // A proof that a symbolic value equals a number under assumptions does
    // not turn it into a numeric dictionary key. Only refutation is used here.
    Ok((verin::decide(ctx, condition)? == Truth::True).then_some(false))
}

fn rational_hash(py: Python<'_>, number: &Rational) -> PyResult<isize> {
    let n = conversion::host_integer(py, number.numerator())?;
    if number.denominator() == &Integer::ONE {
        return n.hash();
    }
    let d = conversion::host_integer(py, number.denominator())?;
    conversion::fraction_type(py)?.call1((n, d))?.hash()
}

fn hash_constants(py: Python<'_>) -> PyResult<(u64, isize)> {
    static CONSTANTS: PyOnceLock<(u64, isize)> = PyOnceLock::new();
    CONSTANTS
        .get_or_try_init(py, || {
            let info = py.import("sys")?.getattr("hash_info")?;
            Ok((
                info.getattr("modulus")?.extract()?,
                info.getattr("imag")?.extract()?,
            ))
        })
        .copied()
}

/// Python's rational hash modulo P = 2^k - 1. Multiplying by 2^exponent
/// rotates modulo P; use the inverse rotation for negative exponents. No
/// allocation proportional to the exponent (which can be far outside f64).
fn dyadic_hash(py: Python<'_>, value: &Dyadic) -> PyResult<isize> {
    let (modulus, _) = hash_constants(py)?;
    let width = 64 - modulus.leading_zeros();
    let shift = value.exponent().rem_euclid(i64::from(width));
    let magnitude = conversion::host_integer(py, &value.mantissa().abs())?.hash()? as u128;
    let hash = ((magnitude << shift) % u128::from(modulus)) as isize;
    Ok(if value.is_negative() { -hash } else { hash })
}
