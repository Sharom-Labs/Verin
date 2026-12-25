//! What is known of a function's size for the comparison of growth
//! ([`super::mrv`]): the comparability class of `F(u)` is at most that of
//! `u` for a function with a pole, an algebraic, or a logarithmic
//! singularity (or none) where `u` tends. At infinity that holds for the
//! functions listed here only, along the real line; every other call is
//! [`Growth::Unknown`], which leaves the limit undecided. Functions that grow
//! or decay as exponentials are replaced by their asymptotic equivalents
//! instead ([`super::equivalent`]).

use verin_kernel::{BuiltinFunction, Expr, FactBits, FunctionId, NodeView};

use super::Gruntz;
use crate::derivative::named::Named;
use crate::limit::outcome::{Outcome, Stop, constant_sign, is_real, soften};

/// The size of a call compared with its arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Growth {
    /// Its class is at most the arguments', and so is its reciprocal's.
    Tame,
    /// Its class is at most the arguments', but it may be far smaller, or
    /// zero arbitrarily far out (or its distance from its limit may be).
    MayVanish,
    Unknown,
}

impl Gruntz<'_, '_> {
    /// The growth of `function(arguments)`, not an exponential, and with no
    /// `y` in the exponent of a power. `may_vanish`: an argument may be far
    /// smaller than its class allows.
    pub(super) fn growth(
        &mut self,
        function: FunctionId,
        arguments: &[Expr],
        may_vanish: bool,
    ) -> Result<Growth, Stop> {
        let ctx = self.ctx;
        let is = |builtin: BuiltinFunction| function == builtin.id();
        if is(BuiltinFunction::Add) || is(BuiltinFunction::Multiply) {
            return Ok(Growth::Tame);
        }
        if is(BuiltinFunction::Magnitude) {
            return Ok(Growth::Tame);
        }
        if is(BuiltinFunction::Power) || is(BuiltinFunction::Sqrt) || is(BuiltinFunction::Log) {
            let natural = is(BuiltinFunction::Power)
                && matches!(ctx.view(arguments[1])?, NodeView::Integer(n) if n.signum() > 0);
            let exponential = matches!(ctx.view(arguments[0])?, NodeView::Call { function, .. }
                if function == BuiltinFunction::Exp.id());
            // 1/sin(y) and log(1 + sin(y)) are unbounded near every zero.
            return Ok(
                if !may_vanish || natural || exponential || self.away_from_zero(arguments[0])? {
                    Growth::Tame
                } else {
                    Growth::Unknown
                },
            );
        }
        let sine = is(BuiltinFunction::Sin) || is(BuiltinFunction::Cos);
        let named = self.named.of(ctx, function);
        if !sine && !is(BuiltinFunction::Tan) && named.is_none() {
            return Ok(Growth::Unknown);
        }
        if sine && is_real(ctx, arguments[0])? {
            // Bounded, whatever the argument does.
            return Ok(match self.limit(arguments[0]) {
                Ok(Outcome::Value(_)) => Growth::Tame,
                Ok(_) | Err(Stop::Undecided | Stop::NeedsSign(_)) => Growth::MayVanish,
                Err(stop) => {
                    soften::<Outcome>(Err(stop))?;
                    Growth::MayVanish
                }
            });
        }
        let mut varying = Vec::new();
        for (index, &argument) in arguments.iter().enumerate() {
            if self.mentions(argument)? {
                varying.push((index, argument));
            }
        }
        let mut finite = true;
        for &(_, argument) in &varying {
            match soften(self.limit(argument))? {
                Some(Outcome::Value(_)) => {}
                Some(Outcome::PositiveInfinity | Outcome::NegativeInfinity) => finite = false,
                _ => return Ok(Growth::Unknown),
            }
        }
        if finite {
            let entire = sine
                || matches!(
                    named,
                    Some(Named::ErrorFunction | Named::ImaginaryErrorFunction)
                );
            return Ok(if !may_vanish || entire {
                Growth::Tame
            } else {
                Growth::Unknown
            });
        }
        // One real argument, the first, tends to an infinity.
        let (Some(named), [(0, u)]) = (named, varying.as_slice()) else {
            return Ok(Growth::Unknown);
        };
        if may_vanish || !is_real(ctx, *u)? {
            return Ok(Growth::Unknown);
        }
        let up = matches!(self.limit(*u)?, Outcome::PositiveInfinity);
        self.growth_at_infinity(named, &arguments[1..], up)
    }

    /// The growth of `named(u, parameters)` for a real `u → ±∞` and fixed
    /// parameters.
    fn growth_at_infinity(
        &mut self,
        named: Named,
        parameters: &[Expr],
        up: bool,
    ) -> Result<Growth, Stop> {
        let ctx = self.ctx;
        let fixed = match parameters {
            [] => true,
            [p] => ctx.facts(*p)?.is_finite_scalar() && is_real(ctx, *p)?,
            _ => false,
        };
        if !fixed {
            return Ok(Growth::Unknown);
        }
        let positive =
            |e: Expr| -> Result<bool, Stop> { Ok(ctx.facts(e)?.bits.contains(FactBits::POSITIVE)) };
        Ok(match (named, parameters) {
            // Compositions of logarithms and roots.
            (
                Named::Arcsin
                | Named::Arccos
                | Named::Arctan
                | Named::Arsinh
                | Named::Arcosh
                | Named::Artanh,
                [],
            ) => Growth::Tame,
            // u·log u, log u or a power of 1/u, log u, and u/log u.
            (Named::LogGamma | Named::LogarithmicIntegral, []) if up => Growth::Tame,
            (Named::Polygamma, [_]) if up => Growth::Tame,
            (Named::LambertW, [k])
                if up && matches!(ctx.view(*k)?, NodeView::Integer(n) if n.is_zero()) =>
            {
                Growth::Tame
            }
            // Bounded, with a tail that oscillates or decays exponentially.
            (
                Named::Tanh
                | Named::ErrorFunction
                | Named::ComplementaryErrorFunction
                | Named::SineIntegral
                | Named::CosineIntegral
                | Named::FresnelSine
                | Named::FresnelCosine
                | Named::AiryAi,
                [],
            ) => Growth::MayVanish,
            (Named::AiryBi | Named::ExponentialIntegral, []) if !up => Growth::MayVanish,
            (Named::ZetaFunction, []) if up => Growth::MayVanish,
            (
                Named::BesselJ
                | Named::BesselY
                | Named::BesselK
                | Named::HankelFirst
                | Named::HankelSecond
                | Named::SphericalJ
                | Named::SphericalY
                | Named::GammaUpper,
                [_],
            ) if up => Growth::MayVanish,
            (Named::GammaLower, [shape]) if up && positive(*shape)? => Growth::MayVanish,
            _ => Growth::Unknown,
        })
    }

    /// Whether `u` tends to an infinity or to a constant known nonzero.
    fn away_from_zero(&mut self, u: Expr) -> Result<bool, Stop> {
        Ok(match soften(self.limit(u))? {
            Some(Outcome::PositiveInfinity | Outcome::NegativeInfinity) => true,
            Some(Outcome::Value(c)) => self.nonzero(c)?,
            _ => false,
        })
    }

    /// Whether the constant `c` is known to be nonzero.
    pub(super) fn nonzero(&self, c: Expr) -> Result<bool, Stop> {
        Ok(self.ctx.facts(c)?.bits.contains(FactBits::NONZERO)
            || soften(constant_sign(self.ctx, c))?.is_some_and(|sign| sign != 0))
    }
}
