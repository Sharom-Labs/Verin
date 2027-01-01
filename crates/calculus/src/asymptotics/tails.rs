//! The coefficients of the asymptotic series of special functions.
//!
//! Each [`Tail`] is a function `F(w)` of a small `w`, with
//! `F(w) = Σ_{n<N} tₙ·wⁿ + O(w^N)` as `w → 0` for every `N`: either the
//! Taylor series of an analytic function, or a divergent Poincaré series
//! from the NIST Digital Library of Mathematical Functions. A special
//! function is an exp-log expression in its tail
//! ([`super::special`]), *exactly*, so nothing is lost by the divergence:
//! two occurrences of one tail cancel, and only a finite number of terms is
//! ever used, with the remainder the cited theorem gives.

use verin_kernel::{Ctx, Error, Expr, Integer, Rational};

use super::constants::{self, ratio, whole};

/// The largest index of a coefficient that is computed.
pub(crate) const LARGEST_INDEX: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Tail {
    /// `log Γ(u) - (u - ½)·log u + u - ½·log 2π`, `w = 1/u` (DLMF 5.11.1).
    LogGamma,
    /// `ψ(u) - log u`, `w = 1/u` (DLMF 5.11.2).
    Digamma,
    /// `ψ⁽ᵐ⁾(u)`, `m ≥ 1`, `w = 1/u` (DLMF 5.15.9).
    Polygamma(u32),
    /// `√π·u·exp(u²)·erfc(u)`, `w = 1/u²` (DLMF 7.12.1).
    ComplementaryError,
    /// `√π·u·exp(-u²)·erfi(u)`, `w = 1/u²` (DLMF 7.12.1 on the imaginary
    /// axis; Dawson's integral, 7.5.1).
    ImaginaryError,
    /// `u·exp(-u)·Ei(u)`, `w = 1/u`, for `u → ±∞` (DLMF 6.12.1, 6.12.2).
    ExponentialIntegral,
    /// `√(2πu)·exp(-u)·I_ν(u)`, `w = 1/u` (DLMF 10.40.1).
    BesselI(Expr),
    /// `√(2u/π)·exp(u)·K_ν(u)`, `w = 1/u` (DLMF 10.40.2).
    BesselK(Expr),
    /// The factor of the cosine in `J_ν`, `w = 1/u²` (DLMF 10.17.3).
    BesselEven(Expr),
    /// `u` times the factor of the sine in `J_ν`, `w = 1/u²`.
    BesselOdd(Expr),
    /// `2√π·u^(1/4)·exp(ζ)·Ai(u)`, `w = 1/ζ`, `ζ = ⅔·u^(3/2)` (DLMF 9.7.5).
    AiryDecaying,
    /// `√π·u^(1/4)·exp(-ζ)·Bi(u)`, `w = 1/ζ` (DLMF 9.7.7).
    AiryGrowing,
    /// The factor of `cos(ζ - π/4)` in `√π·u^(1/4)·Ai(-u)`, `w = 1/ζ²`
    /// (DLMF 9.7.9).
    AiryEven,
    /// `ζ` times the factor of `sin(ζ - π/4)`, `w = 1/ζ²`.
    AiryOdd,
    /// `u·f(u)` with `Si(u) = π/2 - f(u)·cos u - g(u)·sin u`, `w = 1/u²`
    /// (DLMF 6.12.3).
    SineIntegralEven,
    /// `u²·g(u)`, `w = 1/u²` (DLMF 6.12.4).
    SineIntegralOdd,
    /// `sin w`, `cos w`, and `arctan w`.
    Sine,
    Cosine,
    Arctangent,
}

/// `B₀, B₁, …, Bₙ`, with `B₁ = -½`.
fn bernoulli(ctx: &Ctx<'_>, n: usize) -> Result<Vec<Rational>, Error> {
    let run = ctx.run();
    let mut numbers = vec![Rational::ONE];
    for m in 1..=n {
        ctx.check()?;
        // Σ_{k ≤ m} C(m+1, k)·B_k = 0
        let mut total = Rational::ZERO;
        let mut binomial = Integer::ONE;
        for (k, known) in numbers.iter().enumerate() {
            let term = known.multiply(&Rational::from_integer(binomial.clone()), run)?;
            total = total.add(&term, run)?;
            let next = Rational::new(
                binomial.multiply(&Integer::from_u64((m + 1 - k) as u64), run)?,
                Integer::from_u64((k + 1) as u64),
                run,
            )?;
            binomial = next.numerator().clone();
        }
        numbers.push(total.negate().divide(&whole(m as i64 + 1), run)?);
    }
    Ok(numbers)
}

fn factorial(ctx: &Ctx<'_>, n: usize) -> Result<Integer, Error> {
    let mut value = Integer::ONE;
    for k in 2..=n {
        value = value.multiply(&Integer::from_u64(k as u64), ctx.run())?;
    }
    Ok(value)
}

/// `(½)ₙ`.
fn half_rising(ctx: &Ctx<'_>, n: usize) -> Result<Rational, Error> {
    let mut value = Rational::ONE;
    for k in 0..n {
        value = value.multiply(&ratio(2 * k as i64 + 1, 2)?, ctx.run())?;
    }
    Ok(value)
}

fn signed(value: Rational, negative: bool) -> Rational {
    if negative { value.negate() } else { value }
}

/// `aₙ(ν) = (4ν² - 1²)(4ν² - 3²)⋯(4ν² - (2n-1)²)/(n!·8ⁿ)` (DLMF 10.17.1).
fn bessel(ctx: &Ctx<'_>, order: Expr, n: usize) -> Result<Expr, Error> {
    let run = ctx.run();
    if let Some(order) = constants::rational_value(ctx, order)? {
        let square = order.multiply(&order, run)?.multiply(&whole(4), run)?;
        let mut value = Rational::ONE;
        for k in 1..=n as i64 {
            let odd = (2 * k - 1) * (2 * k - 1);
            value = value
                .multiply(&square.subtract(&whole(odd), run)?, run)?
                .divide(&whole(8 * k), run)?;
        }
        return ctx.rational(value);
    }
    let square = ctx.multiply(
        constants::integer(ctx, 4)?,
        ctx.power(order, constants::integer(ctx, 2)?)?,
    )?;
    let mut factors = Vec::with_capacity(n + 1);
    let mut divisor = Rational::ONE;
    for k in 1..=n as i64 {
        let odd = (2 * k - 1) * (2 * k - 1);
        factors.push(ctx.add(square, constants::integer(ctx, -odd)?)?);
        divisor = divisor.multiply(&whole(8 * k), run)?;
    }
    factors.push(ctx.rational(divisor.reciprocal()?)?);
    constants::multiply(ctx, &factors)
}

/// `uₙ = (6n-5)(6n-3)(6n-1)/((2n-1)·216·n)·uₙ₋₁`, `u₀ = 1` (DLMF 9.7.2).
fn airy(ctx: &Ctx<'_>, n: usize) -> Result<Rational, Error> {
    let mut value = Rational::ONE;
    for k in 1..=n as i64 {
        value = value
            .multiply(&whole((6 * k - 5) * (6 * k - 3) * (6 * k - 1)), ctx.run())?
            .divide(&whole((2 * k - 1) * 216 * k), ctx.run())?;
    }
    Ok(value)
}

impl Tail {
    /// `tₙ`; `None` when the series ends before, and the function is the
    /// finite sum (`K_ν` of a half-integer order, DLMF 10.49.12).
    pub(crate) fn coefficient(self, ctx: &Ctx<'_>, n: usize) -> Result<Option<Expr>, Error> {
        let run = ctx.run();
        let odd = n % 2 == 1;
        let value = match self {
            Tail::LogGamma => {
                if !odd {
                    Rational::ZERO
                } else {
                    // n = 2j - 1: B_2j/(2j(2j - 1))
                    let j = n + 1;
                    bernoulli(ctx, j)?[j].divide(&whole((j * (j - 1)) as i64), run)?
                }
            }
            Tail::Digamma => match n {
                0 => Rational::ZERO,
                1 => ratio(-1, 2)?,
                _ if odd => Rational::ZERO,
                _ => bernoulli(ctx, n)?[n].divide(&whole(-(n as i64)), run)?,
            },
            Tail::Polygamma(m) => {
                let m = m as usize;
                let value = if n < m {
                    Rational::ZERO
                } else if n == m {
                    Rational::from_integer(factorial(ctx, m - 1)?)
                } else if n == m + 1 {
                    Rational::from_integer(factorial(ctx, m)?).divide(&whole(2), run)?
                } else if (n - m) % 2 == 1 {
                    Rational::ZERO
                } else {
                    // j = n - m: B_j·(j + m - 1)!/j!
                    let j = n - m;
                    bernoulli(ctx, j)?[j]
                        .multiply(&Rational::from_integer(factorial(ctx, n - 1)?), run)?
                        .divide(&Rational::from_integer(factorial(ctx, j)?), run)?
                };
                signed(value, m.is_multiple_of(2))
            }
            Tail::ComplementaryError => signed(half_rising(ctx, n)?, odd),
            Tail::ImaginaryError => half_rising(ctx, n)?,
            Tail::ExponentialIntegral => Rational::from_integer(factorial(ctx, n)?),
            Tail::BesselI(order) => {
                let value = bessel(ctx, order, n)?;
                return Ok(Some(if odd {
                    constants::negate(ctx, value)?
                } else {
                    value
                }));
            }
            Tail::BesselK(order) => {
                let value = bessel(ctx, order, n)?;
                let ended = constants::rational_value(ctx, value)?.is_some_and(|v| v.is_zero());
                return Ok((!ended).then_some(value));
            }
            Tail::BesselEven(order) | Tail::BesselOdd(order) => {
                let index = 2 * n + usize::from(matches!(self, Tail::BesselOdd(_)));
                let value = bessel(ctx, order, index)?;
                return Ok(Some(if odd {
                    constants::negate(ctx, value)?
                } else {
                    value
                }));
            }
            Tail::AiryDecaying => signed(airy(ctx, n)?, odd),
            Tail::AiryGrowing => airy(ctx, n)?,
            Tail::AiryEven => signed(airy(ctx, 2 * n)?, odd),
            Tail::AiryOdd => signed(airy(ctx, 2 * n + 1)?, odd),
            Tail::SineIntegralEven => signed(Rational::from_integer(factorial(ctx, 2 * n)?), odd),
            Tail::SineIntegralOdd => {
                signed(Rational::from_integer(factorial(ctx, 2 * n + 1)?), odd)
            }
            Tail::Sine if !odd => Rational::ZERO,
            Tail::Cosine if odd => Rational::ZERO,
            Tail::Sine | Tail::Cosine => signed(
                Rational::from_integer(factorial(ctx, n)?).reciprocal()?,
                n / 2 % 2 == 1,
            ),
            Tail::Arctangent if !odd => Rational::ZERO,
            Tail::Arctangent => signed(ratio(1, n as i64)?, n / 2 % 2 == 1),
        };
        ctx.rational(value).map(Some)
    }
}

/// The coefficient of `s^(k+m)·ℓ₂^m`, `s = 1/ℓ₁`, in
/// `W - ℓ₁ + ℓ₂ = Σ_{k≥0, m≥1} (-1)ᵏ/m!·[k+m, k+1]·ℓ₁^(-k-m)·ℓ₂^m`, with
/// unsigned Stirling numbers of the first kind (R. M. Corless, G. H.
/// Gonnet, D. E. G. Hare, D. J. Jeffrey, and D. E. Knuth, *On the Lambert W
/// function*, 1996, equation 4.20; N. G. de Bruijn, *Asymptotic Methods in
/// Analysis*, section 2.4, proves that it converges for large `ℓ₁`).
pub(crate) fn lambert(ctx: &Ctx<'_>, k: usize, m: usize) -> Result<Rational, Error> {
    let run = ctx.run();
    let n = k + m;
    // Row n of the Stirling numbers: c(n+1, j) = n·c(n, j) + c(n, j-1).
    let mut row = vec![Integer::ONE];
    for i in 0..n {
        ctx.check()?;
        let mut next = vec![Integer::ZERO; i + 2];
        for (j, value) in row.iter().enumerate() {
            next[j] = next[j].add(&value.multiply(&Integer::from_u64(i as u64), run)?);
            next[j + 1] = next[j + 1].add(value);
        }
        row = next;
    }
    let value = Rational::new(row[k + 1].clone(), factorial(ctx, m)?, run)?;
    Ok(signed(value, k % 2 == 1))
}
