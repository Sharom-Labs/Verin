//! Special functions as exp-log expressions in their tails, for real
//! arguments tending to an infinity.
//!
//! Each formula is an identity that defines the tail, and the tail has the
//! asymptotic series of [`super::tails`]. The path is real, so each series
//! is used inside its sector; the sectors, in which the same series holds
//! for a complex argument, are kept with the answer ([`Use`]).

use verin_kernel::{Expr, Rational};

use super::constants::{self, whole};
use super::engine::Engine;
use super::read::Tendency;
use super::tails::Tail;
use crate::derivative::named::Named;
use crate::limit::outcome::{Stop, is_real};

/// A series of a special function that an expansion rests on.
#[derive(Clone, Debug)]
pub struct Use {
    /// The function's registered name.
    pub function: &'static str,
    /// The series holds for `|arg z| < sector·π` of the function's argument
    /// `z`, or `|arg(-z)|` where `reflected`, uniformly in closed
    /// subsectors. `None`: used along the real axis only.
    pub sector: Option<Rational>,
    pub reflected: bool,
    /// Where the series and its sector are stated.
    pub source: &'static str,
}

/// Shifts of a gamma argument that are written out.
const LARGEST_SHIFT: u64 = 24;

impl Engine<'_, '_> {
    fn uses(
        &mut self,
        named: Named,
        sector: Option<(i64, i64)>,
        reflected: bool,
        source: &'static str,
    ) -> Result<(), Stop> {
        let sector = match sector {
            Some((p, q)) => Some(constants::ratio(p, q)?),
            None => None,
        };
        let function = named.name();
        if !self
            .used
            .iter()
            .any(|u| u.function == function && u.source == source && u.reflected == reflected)
        {
            self.used.push(Use {
                function,
                sector,
                reflected,
                source,
            });
        }
        Ok(())
    }

    /// `named(arguments)`, whose arguments have been read as `read`.
    pub(crate) fn special(
        &mut self,
        named: Named,
        arguments: &[Expr],
        read: &[Expr],
    ) -> Result<Expr, Stop> {
        let ctx = self.ctx;
        let u = match read {
            [u] | [u, _] => *u,
            _ => return self.undecided("a function without a known expansion at infinity"),
        };
        for &argument in arguments {
            if !is_real(ctx, argument)? {
                return self.undecided("a special function of an argument that is not real");
            }
        }
        // Parameters (an order) must not vary.
        let order = match read {
            [_, order] => {
                if self.fastest(*order)?.is_some() {
                    return self.undecided("a special function whose order varies");
                }
                Some(*order)
            }
            _ => None,
        };
        if let Some(value) = self.elementary(named, u)? {
            return Ok(value);
        }
        if named == Named::LambertW {
            return self.lambert(u, order);
        }
        let up = match self.tendency(u)? {
            Tendency::Infinite(1) => true,
            Tendency::Infinite(-1) => false,
            _ => {
                return self.undecided("a special function at a finite limit of its argument");
            }
        };
        let inverse = self.power_germ(u, &whole(-1))?;
        match (named, order) {
            (Named::LogGamma, None) if up => {
                self.uses(named, Some((1, 1)), false, "DLMF 5.11.1")?;
                self.log_gamma(u)
            }
            (Named::GammaFunction, None) if up => {
                self.uses(named, Some((1, 1)), false, "DLMF 5.11.1")?;
                let log = self.log_gamma(u)?;
                self.exponential_germ(log)
            }
            (Named::Polygamma, Some(order)) if up => {
                let Some(m) = constants::rational_value(ctx, order)?
                    .filter(Rational::is_integer)
                    .and_then(|m| m.numerator().to_i64())
                    .filter(|m| (0..=40).contains(m))
                else {
                    return self.undecided(
                        "a polygamma function of an order that is not a small natural number",
                    );
                };
                if m == 0 {
                    self.uses(named, Some((1, 1)), false, "DLMF 5.11.2")?;
                    let tail = self.tail(Tail::Digamma, inverse)?;
                    let log = self.logarithm_germ(u)?;
                    return Ok(ctx.add(log, tail)?);
                }
                self.uses(named, Some((1, 1)), false, "DLMF 5.15.9")?;
                self.tail(Tail::Polygamma(m as u32), inverse)
            }
            (Named::ComplementaryErrorFunction | Named::ErrorFunction, None) => {
                self.uses(named, Some((3, 4)), !up, "DLMF 7.12.1")?;
                // erfc(-u) = 2 - erfc(u), erf = 1 - erfc.
                let large = if up { u } else { constants::negate(ctx, u)? };
                let small = self.gaussian_tail(large, Tail::ComplementaryError, -1)?;
                let complementary = if up {
                    small
                } else {
                    constants::subtract(ctx, constants::integer(ctx, 2)?, small)?
                };
                Ok(if named == Named::ErrorFunction {
                    constants::subtract(ctx, constants::integer(ctx, 1)?, complementary)?
                } else {
                    complementary
                })
            }
            (Named::ImaginaryErrorFunction, None) => {
                self.uses(named, None, false, "DLMF 7.12.1 and 7.5.1")?;
                // Odd, and so is the formula.
                self.gaussian_tail(u, Tail::ImaginaryError, 1)
            }
            (Named::ExponentialIntegral, None) => {
                self.uses(named, None, false, "DLMF 6.12.1 and 6.12.2")?;
                self.exponential_integral(u)
            }
            (Named::LogarithmicIntegral, None) if up => {
                self.uses(named, None, false, "DLMF 6.2.8 and 6.12.2")?;
                let log = self.logarithm_germ(u)?;
                self.exponential_integral(log)
            }
            (Named::HyperbolicSineIntegral, None) => {
                self.uses(named, None, false, "DLMF 6.2.15, 6.12.1, and 6.12.2")?;
                self.hyperbolic_integral(u, -1)
            }
            (Named::HyperbolicCosineIntegral, None) if up => {
                self.uses(named, None, false, "DLMF 6.2.16, 6.12.1, and 6.12.2")?;
                self.hyperbolic_integral(u, 1)
            }
            (Named::BesselI, Some(_)) | (Named::BesselK, Some(_)) if up => {
                let order = order.unwrap_or(u);
                let (tail, sign, factor) = if named == Named::BesselI {
                    self.uses(named, Some((1, 2)), false, "DLMF 10.40.1")?;
                    // 1/√(2πu)
                    let two = constants::integer(ctx, 2)?;
                    let inside = constants::multiply(ctx, &[two, constants::pi(ctx)?, u])?;
                    (
                        Tail::BesselI(order),
                        1,
                        self.power_germ(inside, &constants::ratio(-1, 2)?)?,
                    )
                } else {
                    self.uses(named, Some((3, 2)), false, "DLMF 10.40.2")?;
                    // √(π/(2u))
                    let half = ctx.rational(constants::ratio(1, 2)?)?;
                    let inside = constants::multiply(ctx, &[half, constants::pi(ctx)?, inverse])?;
                    (
                        Tail::BesselK(order),
                        -1,
                        self.power_germ(inside, &constants::ratio(1, 2)?)?,
                    )
                };
                let tail = self.tail(tail, inverse)?;
                let growth = self.exponential_germ(constants::scaled(ctx, &whole(sign), u)?)?;
                Ok(constants::multiply(ctx, &[factor, growth, tail])?)
            }
            (Named::AiryAi | Named::AiryBi, None) if up => {
                let decays = named == Named::AiryAi;
                let (sector, source) = if decays {
                    ((1, 1), "DLMF 9.7.5")
                } else {
                    ((1, 3), "DLMF 9.7.7")
                };
                self.uses(named, Some(sector), false, source)?;
                let (zeta, small) = self.airy_phase(u)?;
                let tail = if decays {
                    Tail::AiryDecaying
                } else {
                    Tail::AiryGrowing
                };
                let tail = self.tail(tail, small)?;
                let sign = if decays { -1 } else { 1 };
                let growth = self.exponential_germ(constants::scaled(ctx, &whole(sign), zeta)?)?;
                let quarter = self.power_germ(u, &constants::ratio(-1, 4)?)?;
                let front = if decays {
                    constants::ratio(1, 2)?
                } else {
                    whole(1)
                };
                let root = constants::power(ctx, constants::pi(ctx)?, &constants::ratio(-1, 2)?)?;
                Ok(constants::multiply(
                    ctx,
                    &[ctx.rational(front)?, root, quarter, growth, tail],
                )?)
            }
            _ => self.undecided("a special function without an expansion in this direction"),
        }
    }

    /// `ζ = ⅔·u^(3/2)` and `1/ζ`.
    pub(crate) fn airy_phase(&mut self, u: Expr) -> Result<(Expr, Expr), Stop> {
        let ctx = self.ctx;
        let power = self.power_germ(u, &constants::ratio(3, 2)?)?;
        let inverse = self.power_germ(u, &constants::ratio(-3, 2)?)?;
        Ok((
            constants::scaled(ctx, &constants::ratio(2, 3)?, power)?,
            constants::scaled(ctx, &constants::ratio(3, 2)?, inverse)?,
        ))
    }

    /// `exp(±u²)/(√π·u)·tail(1/u²)`.
    fn gaussian_tail(&mut self, u: Expr, tail: Tail, sign: i64) -> Result<Expr, Stop> {
        let ctx = self.ctx;
        let square = self.power_germ(u, &whole(2))?;
        let small = self.power_germ(u, &whole(-2))?;
        let inverse = self.power_germ(u, &whole(-1))?;
        let tail = self.tail(tail, small)?;
        let growth = self.exponential_germ(constants::scaled(ctx, &whole(sign), square)?)?;
        let root = constants::power(ctx, constants::pi(ctx)?, &constants::ratio(-1, 2)?)?;
        Ok(constants::multiply(ctx, &[root, inverse, growth, tail])?)
    }

    /// `Ei(u) = exp(u)/u·tail(1/u)`, also for `u → -∞`.
    fn exponential_integral(&mut self, u: Expr) -> Result<Expr, Stop> {
        let ctx = self.ctx;
        let inverse = self.power_germ(u, &whole(-1))?;
        let tail = self.tail(Tail::ExponentialIntegral, inverse)?;
        let growth = self.exponential_germ(u)?;
        Ok(constants::multiply(ctx, &[inverse, growth, tail])?)
    }

    /// `(Ei(u) ± Ei(-u))/2`: `Chi` and `Shi` (the latter for both signs of
    /// `u`, being odd as the formula is).
    fn hyperbolic_integral(&mut self, u: Expr, sign: i64) -> Result<Expr, Stop> {
        let ctx = self.ctx;
        let first = self.exponential_integral(u)?;
        let second = self.exponential_integral(constants::negate(ctx, u)?)?;
        let half = constants::ratio(1, 2)?;
        let other = constants::ratio(sign, 2)?;
        Ok(ctx.add(
            constants::scaled(ctx, &half, first)?,
            constants::scaled(ctx, &other, second)?,
        )?)
    }

    /// `log Γ(u) = (u - ½)·log u - u + ½·log 2π + tail(1/u)` for `u → +∞`.
    /// Arguments that differ by an integer share one tail, by
    /// `Γ(u + 1) = u·Γ(u)` (DLMF 5.5.1).
    fn log_gamma(&mut self, u: Expr) -> Result<Expr, Stop> {
        let ctx = self.ctx;
        for (known, log) in self.gammas.clone() {
            let difference = constants::subtract(ctx, u, known)?;
            let Some(shift) = constants::rational_value(ctx, difference)?
                .filter(Rational::is_integer)
                .and_then(|shift| shift.numerator().to_i64())
                .filter(|shift| shift.unsigned_abs() <= LARGEST_SHIFT)
            else {
                continue;
            };
            let mut terms = vec![log];
            let (start, sign) = if shift >= 0 { (known, 1) } else { (u, -1) };
            for k in 0..shift.abs() {
                let factor = ctx.add(start, constants::integer(ctx, k)?)?;
                let log = self.logarithm_germ(factor)?;
                terms.push(constants::scaled(ctx, &whole(sign), log)?);
            }
            return Ok(constants::add(ctx, &terms)?);
        }
        let inverse = self.power_germ(u, &whole(-1))?;
        let tail = self.tail(Tail::LogGamma, inverse)?;
        let log = self.logarithm_germ(u)?;
        let half = constants::ratio(1, 2)?;
        let two_pi = constants::scaled(ctx, &whole(2), constants::pi(ctx)?)?;
        let result = constants::add(
            ctx,
            &[
                ctx.multiply(u, log)?,
                constants::scaled(ctx, &half.negate(), log)?,
                constants::negate(ctx, u)?,
                constants::scaled(ctx, &half, constants::logarithm(ctx, two_pi)?)?,
                tail,
            ],
        )?;
        self.gammas.push((u, result));
        Ok(result)
    }

    /// `W₀(u)` for `u → +∞`, and `W₋₁(u)` for `u → 0⁻`:
    /// `ℓ₁ - ℓ₂ + tail`, with `ℓ₁ = log u`, `ℓ₂ = log ℓ₁`, and for `W₋₁`
    /// `ℓ₁ = log(-u)`, `ℓ₂ = log(-ℓ₁)`.
    fn lambert(&mut self, u: Expr, branch: Option<Expr>) -> Result<Expr, Stop> {
        let ctx = self.ctx;
        let branch = match branch {
            None => Some(Rational::ZERO),
            Some(branch) => constants::rational_value(ctx, branch)?,
        };
        let principal = match branch {
            Some(branch) if branch.is_zero() => true,
            Some(branch) if branch == whole(-1) => false,
            _ => return self.undecided("a branch of Lambert's function that is not real"),
        };
        let Some(term) = self.leading(u)? else {
            return self.undecided("Lambert's function at zero");
        };
        let sign = self.sign_of_constant(term.coefficient)?;
        let positive = match (principal, term.monomial.growth(), sign) {
            (true, 1, 1) => u,
            (false, -1, -1) => constants::negate(ctx, u)?,
            _ => {
                return self.undecided("Lambert's function at a finite limit of its argument");
            }
        };
        self.uses(Named::LambertW, None, false, "DLMF 4.13.10 and 4.13.11")?;
        let first = self.logarithm_germ(positive)?;
        let second = if principal {
            self.logarithm_germ(first)?
        } else {
            self.logarithm_germ(constants::negate(ctx, first)?)?
        };
        let s = self.power_germ(first, &whole(-1))?;
        let t = constants::unguarded(ctx, ctx.multiply(second, s)?)?;
        let tail = self.lambert_atom(s, t)?;
        Ok(constants::add(
            ctx,
            &[first, constants::negate(ctx, second)?, tail],
        )?)
    }

    /// Hyperbolic functions and the inverse functions, by their exact
    /// exp-log forms, and `arctan`.
    fn elementary(&mut self, named: Named, u: Expr) -> Result<Option<Expr>, Stop> {
        let ctx = self.ctx;
        let one = constants::integer(ctx, 1)?;
        let half = constants::ratio(1, 2)?;
        Ok(Some(match named {
            Named::Sinh | Named::Cosh | Named::Tanh => {
                let up = self.exponential_germ(u)?;
                let down = self.exponential_germ(constants::negate(ctx, u)?)?;
                let sine = constants::subtract(ctx, up, down)?;
                let cosine = ctx.add(up, down)?;
                match named {
                    Named::Sinh => constants::scaled(ctx, &half, sine)?,
                    Named::Cosh => constants::scaled(ctx, &half, cosine)?,
                    _ => {
                        let inverse = self.power_germ(cosine, &whole(-1))?;
                        ctx.multiply(sine, inverse)?
                    }
                }
            }
            Named::Arsinh => {
                // Odd: log(u + √(u² + 1)) without cancellation.
                let sign = self.sign(u)?;
                if sign == 0 {
                    return Ok(Some(constants::integer(ctx, 0)?));
                }
                let size = constants::scaled(ctx, &whole(i64::from(sign)), u)?;
                let inside = ctx.add(self.power_germ(size, &whole(2))?, one)?;
                let root = self.power_germ(inside, &half)?;
                let log = self.logarithm_germ(ctx.add(size, root)?)?;
                constants::scaled(ctx, &whole(i64::from(sign)), log)?
            }
            Named::Arcosh => {
                // Real for u ≥ 1 only.
                let below = constants::subtract(ctx, u, one)?;
                if self.sign(below)? != 1 {
                    return self.undecided("arcosh of an argument that is not above 1");
                }
                let square = self.power_germ(u, &whole(2))?;
                let inside = constants::subtract(ctx, square, one)?;
                let root = self.power_germ(inside, &half)?;
                self.logarithm_germ(ctx.add(u, root)?)?
            }
            Named::Artanh => {
                let above = ctx.add(one, u)?;
                let below = constants::subtract(ctx, one, u)?;
                let first = self.logarithm_germ(above)?;
                let second = self.logarithm_germ(below)?;
                constants::scaled(ctx, &half, constants::subtract(ctx, first, second)?)?
            }
            Named::Arctan => {
                let (centre, small) = match self.tendency(u)? {
                    Tendency::Infinite(sign) => {
                        // arctan u = ±π/2 - arctan(1/u)
                        let quarter = constants::scaled(
                            ctx,
                            &constants::ratio(i64::from(sign), 2)?,
                            constants::pi(ctx)?,
                        )?;
                        let inverse = self.power_germ(u, &whole(-1))?;
                        (quarter, constants::negate(ctx, inverse)?)
                    }
                    Tendency::Finite(a) => {
                        // arctan u = arctan a + arctan((u - a)/(1 + a·u)),
                        // for u near a, where 1 + a·u is near 1 + a² > 0.
                        let difference = constants::subtract(ctx, u, a)?;
                        let below = ctx.add(one, ctx.multiply(a, u)?)?;
                        let inverse = self.power_germ(below, &whole(-1))?;
                        (
                            Named::Arctan.call(ctx, &[a])?,
                            ctx.multiply(difference, inverse)?,
                        )
                    }
                };
                let small = constants::unguarded(ctx, small)?;
                let tail = self.tail(Tail::Arctangent, small)?;
                ctx.add(constants::unguarded(ctx, centre)?, tail)?
            }
            _ => return Ok(None),
        }))
    }
}
