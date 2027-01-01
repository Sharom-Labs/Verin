//! A real function as a sum of waves with amplitudes from a Hardy field.

use verin_kernel::{BuiltinFunction as F, Ctx, Expr, IdMap, NodeView};

use crate::asymptotics::constants::{self, whole};
use crate::asymptotics::engine::Engine;
use crate::asymptotics::flat::Coefficients;
use crate::asymptotics::read::Tendency;
use crate::asymptotics::tails::Tail;
use crate::derivative::named::Named;
use crate::limit::outcome::{Stop, is_real};

/// Waves of one function.
const LARGEST_COUNT: usize = 40;
/// Natural powers that are multiplied out.
const LARGEST_POWER: i64 = 8;
/// Growing terms of a phase.
const LARGEST_PHASE: usize = 12;

/// `cosine·cos(phase) + sine·sin(phase)`; the phase is a sum of growing
/// terms only and tends to `+∞`.
#[derive(Clone, Debug)]
pub(crate) struct Wave {
    pub(crate) phase: Expr,
    pub(crate) cosine: Expr,
    pub(crate) sine: Expr,
}

/// `rest + Σ waves`, the phases different from each other.
#[derive(Clone, Debug)]
pub(crate) struct Waves {
    pub(crate) rest: Expr,
    pub(crate) waves: Vec<Wave>,
}

/// Whether a function that can oscillate occurs in `e`.
pub(crate) fn oscillates(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Stop> {
    let mut stack = vec![e];
    let mut seen = verin_kernel::IdSet::default();
    while let Some(e) = stack.pop() {
        if !seen.insert(e) {
            continue;
        }
        ctx.check().map_err(verin_kernel::Error::from)?;
        match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } => {
                if function == F::Sin.id() || function == F::Cos.id() {
                    return Ok(true);
                }
                let named =
                    ctx.registry()
                        .function_descriptor(function)
                        .is_some_and(|descriptor| {
                            [
                                Named::BesselJ,
                                Named::BesselY,
                                Named::AiryAi,
                                Named::AiryBi,
                                Named::SineIntegral,
                                Named::CosineIntegral,
                            ]
                            .iter()
                            .any(|named| named.name() == descriptor.name)
                        });
                if named {
                    return Ok(true);
                }
                stack.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, .. } => stack.push(value),
            _ => {}
        }
    }
    Ok(false)
}

impl Engine<'_, '_> {
    /// `e` as waves. Parts that do not oscillate are read as germs, with
    /// `memo` shared among them.
    pub(crate) fn waves(&mut self, e: Expr, memo: &mut IdMap<Expr, Expr>) -> Result<Waves, Stop> {
        self.charge(1)?;
        let ctx = self.ctx;
        if !oscillates(ctx, e)? {
            return Ok(Waves {
                rest: self.read(e, memo)?,
                waves: Vec::new(),
            });
        }
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(e)?
        else {
            return self.undecided("an oscillating function with conditions");
        };
        let is = |builtin: F| function == builtin.id();
        if is(F::Add) {
            let mut total = self.still(constants::integer(ctx, 0)?);
            for &term in arguments {
                let part = self.waves(term, memo)?;
                total = self.add_waves(total, part)?;
            }
            return Ok(total);
        }
        if is(F::Multiply) {
            let mut total = self.still(constants::integer(ctx, 1)?);
            for &factor in arguments {
                let part = self.waves(factor, memo)?;
                total = self.multiply_waves(&total, &part)?;
            }
            return Ok(total);
        }
        if is(F::Power)
            && let Some(n) = constants::rational_value(ctx, arguments[1])?
                .filter(verin_kernel::Rational::is_integer)
                .and_then(|n| n.numerator().to_i64())
                .filter(|n| (1..=LARGEST_POWER).contains(n))
        {
            let base = self.waves(arguments[0], memo)?;
            let mut total = base.clone();
            for _ in 1..n {
                total = self.multiply_waves(&total, &base)?;
            }
            return Ok(total);
        }
        if (is(F::Sin) || is(F::Cos)) && !oscillates(ctx, arguments[0])? {
            if !is_real(ctx, arguments[0])? {
                return self.undecided("a sine or cosine of an argument that is not real");
            }
            let u = self.read(arguments[0], memo)?;
            let (zero, one) = (constants::integer(ctx, 0)?, constants::integer(ctx, 1)?);
            return if is(F::Sin) {
                self.wave(u, zero, one)
            } else {
                self.wave(u, one, zero)
            };
        }
        if let Some(named) = self.named.of(ctx, function) {
            return self.special_waves(e, named, arguments, memo);
        }
        self.undecided(super::INSIDE)
    }

    fn still(&self, rest: Expr) -> Waves {
        Waves {
            rest,
            waves: Vec::new(),
        }
    }

    /// `a·cos u + b·sin u` for any real germ `u`.
    fn wave(&mut self, u: Expr, a: Expr, b: Expr) -> Result<Waves, Stop> {
        let ctx = self.ctx;
        let (sine, cosine, phase, sign) = if let Tendency::Infinite(sign) = self.tendency(u)? {
            let flat = self.flat(u, LARGEST_PHASE, Coefficients::AsTheyAre)?;
            let growing: Vec<_> = flat
                .terms
                .iter()
                .take_while(|term| term.monomial.growth() > 0)
                .cloned()
                .collect();
            if !flat.exact && growing.len() == flat.terms.len() {
                return self.undecided("a phase with too many growing terms");
            }
            let mut parts = Vec::with_capacity(growing.len());
            for term in growing {
                if !is_real(ctx, term.coefficient)? {
                    return self.undecided("a phase that is not real");
                }
                parts.push(ctx.multiply(term.coefficient, term.monomial.to_expr(ctx)?)?);
            }
            let phase = constants::add(ctx, &parts)?;
            let offset = constants::unguarded(ctx, constants::subtract(ctx, u, phase)?)?;
            (
                self.trigonometric_germ(offset, Tail::Sine)?,
                self.trigonometric_germ(offset, Tail::Cosine)?,
                phase,
                sign,
            )
        } else {
            let sine = self.trigonometric_germ(u, Tail::Sine)?;
            let cosine = self.trigonometric_germ(u, Tail::Cosine)?;
            let rest = ctx.add(ctx.multiply(a, cosine)?, ctx.multiply(b, sine)?)?;
            return Ok(self.still(rest));
        };
        // With u = φ + δ: a·cos u + b·sin u
        //   = (a·cos δ + b·sin δ)·cos φ + (b·cos δ - a·sin δ)·sin φ.
        let along = ctx.add(ctx.multiply(a, cosine)?, ctx.multiply(b, sine)?)?;
        let across = constants::subtract(ctx, ctx.multiply(b, cosine)?, ctx.multiply(a, sine)?)?;
        let (phase, across) = if sign < 0 {
            (
                constants::negate(ctx, phase)?,
                constants::negate(ctx, across)?,
            )
        } else {
            (phase, across)
        };
        Ok(Waves {
            rest: constants::integer(ctx, 0)?,
            waves: vec![Wave {
                phase,
                cosine: along,
                sine: across,
            }],
        })
    }

    fn add_waves(&mut self, mut a: Waves, b: Waves) -> Result<Waves, Stop> {
        let ctx = self.ctx;
        a.rest = constants::unguarded(ctx, ctx.add(a.rest, b.rest)?)?;
        for wave in b.waves {
            self.charge(1)?;
            let mut same = None;
            for (index, known) in a.waves.iter().enumerate() {
                let difference = constants::subtract(ctx, known.phase, wave.phase)?;
                if constants::formally_zero(ctx, difference)? {
                    same = Some(index);
                    break;
                }
            }
            if let Some(index) = same {
                let known = &mut a.waves[index];
                known.cosine = constants::unguarded(ctx, ctx.add(known.cosine, wave.cosine)?)?;
                known.sine = constants::unguarded(ctx, ctx.add(known.sine, wave.sine)?)?;
            } else {
                a.waves.push(wave);
            }
        }
        if a.waves.len() > LARGEST_COUNT {
            return self.undecided("too many waves");
        }
        Ok(a)
    }

    fn scale_waves(&mut self, a: &Waves, factor: Expr) -> Result<Waves, Stop> {
        let ctx = self.ctx;
        let times = |e: Expr| -> Result<Expr, verin_kernel::Error> {
            constants::unguarded(ctx, ctx.multiply(factor, e)?)
        };
        let mut waves = Vec::with_capacity(a.waves.len());
        for wave in &a.waves {
            waves.push(Wave {
                phase: wave.phase,
                cosine: times(wave.cosine)?,
                sine: times(wave.sine)?,
            });
        }
        Ok(Waves {
            rest: times(a.rest)?,
            waves,
        })
    }

    /// By the product formulas: with half sums at the sum and the difference
    /// of two phases.
    fn multiply_waves(&mut self, a: &Waves, b: &Waves) -> Result<Waves, Stop> {
        let ctx = self.ctx;
        // rest_a·b + rest_b·(waves of a)
        let mut total = self.scale_waves(b, a.rest)?;
        let only_waves = Waves {
            rest: constants::integer(ctx, 0)?,
            waves: a.waves.clone(),
        };
        let other = self.scale_waves(&only_waves, b.rest)?;
        total = self.add_waves(total, other)?;
        let half = constants::ratio(1, 2)?;
        for p in &a.waves {
            for q in &b.waves {
                self.charge(4)?;
                let cc = ctx.multiply(p.cosine, q.cosine)?;
                let ss = ctx.multiply(p.sine, q.sine)?;
                let cs = ctx.multiply(p.cosine, q.sine)?;
                let sc = ctx.multiply(p.sine, q.cosine)?;
                let halved = |e: Expr| constants::scaled(ctx, &half, e);
                // cos p·cos q = ½(cos(p-q) + cos(p+q)),
                // sin p·sin q = ½(cos(p-q) - cos(p+q)),
                // cos p·sin q = ½(sin(p+q) - sin(p-q)),
                // sin p·cos q = ½(sin(p+q) + sin(p-q)).
                let sum = ctx.add(p.phase, q.phase)?;
                let difference = constants::subtract(ctx, p.phase, q.phase)?;
                let at_sum = self.wave(
                    sum,
                    halved(constants::subtract(ctx, cc, ss)?)?,
                    halved(ctx.add(cs, sc)?)?,
                )?;
                let at_difference = if constants::formally_zero(ctx, difference)? {
                    self.still(halved(ctx.add(cc, ss)?)?)
                } else {
                    self.wave(
                        difference,
                        halved(ctx.add(cc, ss)?)?,
                        halved(constants::subtract(ctx, sc, cs)?)?,
                    )?
                };
                total = self.add_waves(total, at_sum)?;
                total = self.add_waves(total, at_difference)?;
            }
        }
        Ok(total)
    }

    /// Special functions with an amplitude and a phase. `P` and `Q` are
    /// defined by the pair of functions (`J` and `Y`, `Ai` and `Bi`, `Si`
    /// and `Ci`), so the formulas are identities.
    fn special_waves(
        &mut self,
        e: Expr,
        named: Named,
        arguments: &[Expr],
        memo: &mut IdMap<Expr, Expr>,
    ) -> Result<Waves, Stop> {
        let ctx = self.ctx;
        for &argument in arguments {
            if oscillates(ctx, argument)? {
                return self.undecided(super::INSIDE);
            }
            if !is_real(ctx, argument)? {
                return self.undecided("a special function of an argument that is not real");
            }
        }
        let Some((&first, others)) = arguments.split_first() else {
            return self.undecided("a function without arguments");
        };
        let u = self.read(first, memo)?;
        let Tendency::Infinite(direction) = self.tendency(u)? else {
            let germ = self.read(e, memo)?;
            return Ok(self.still(germ));
        };
        let pi = constants::pi(ctx)?;
        let quarter = constants::scaled(ctx, &constants::ratio(1, 4)?, pi)?;
        match (named, others, direction) {
            // √(2/(πu))·(cos ω·P - sin ω·Q), √(2/(πu))·(sin ω·P + cos ω·Q),
            // ω = u - νπ/2 - π/4 (DLMF 10.17.3, 10.17.4)
            (Named::BesselJ | Named::BesselY, &[order], 1) => {
                if ctx.has_free_symbol(order, self.scale.y)? {
                    return self.undecided("a Bessel function whose order varies");
                }
                // Records where the order is defined.
                let order = self.read(order, memo)?;
                let small = self.power_germ(u, &whole(-2))?;
                let inverse = self.power_germ(u, &whole(-1))?;
                let even = self.tail(Tail::BesselEven(order), small)?;
                let odd = self.tail(Tail::BesselOdd(order), small)?;
                let odd = ctx.multiply(inverse, odd)?;
                let inside = constants::multiply(
                    ctx,
                    &[
                        constants::integer(ctx, 2)?,
                        constants::reciprocal(ctx, pi)?,
                        inverse,
                    ],
                )?;
                let size = self.power_germ(inside, &constants::ratio(1, 2)?)?;
                let turn =
                    ctx.multiply(constants::scaled(ctx, &constants::ratio(1, 2)?, pi)?, order)?;
                let phase = constants::subtract(ctx, constants::subtract(ctx, u, turn)?, quarter)?;
                let (even, odd) = (ctx.multiply(size, even)?, ctx.multiply(size, odd)?);
                if named == Named::BesselJ {
                    self.wave(phase, even, constants::negate(ctx, odd)?)
                } else {
                    self.wave(phase, odd, even)
                }
            }
            // With z = -u, ζ = ⅔·z^(3/2), ω = ζ - π/4:
            // Ai(-z) = (cos ω·P + sin ω·Q)/(√π·z^(1/4)),
            // Bi(-z) = (-sin ω·P + cos ω·Q)/(√π·z^(1/4)) (DLMF 9.7.9, 9.7.11)
            (Named::AiryAi | Named::AiryBi, &[], -1) => {
                let z = constants::negate(ctx, u)?;
                let (zeta, inverse) = self.airy_phase(z)?;
                let small = self.power_germ(inverse, &whole(2))?;
                let even = self.tail(Tail::AiryEven, small)?;
                let odd = self.tail(Tail::AiryOdd, small)?;
                let odd = ctx.multiply(inverse, odd)?;
                let size = ctx.multiply(
                    constants::power(ctx, pi, &constants::ratio(-1, 2)?)?,
                    self.power_germ(z, &constants::ratio(-1, 4)?)?,
                )?;
                let phase = constants::subtract(ctx, zeta, quarter)?;
                let (even, odd) = (ctx.multiply(size, even)?, ctx.multiply(size, odd)?);
                if named == Named::AiryAi {
                    self.wave(phase, even, odd)
                } else {
                    self.wave(phase, odd, constants::negate(ctx, even)?)
                }
            }
            // Si(u) = π/2 - f·cos u - g·sin u, odd; Ci(u) = f·sin u - g·cos u
            // (DLMF 6.2.19, 6.2.20)
            (Named::SineIntegral | Named::CosineIntegral, &[], direction)
                if direction == 1 || named == Named::SineIntegral =>
            {
                let large = constants::scaled(ctx, &whole(i64::from(direction)), u)?;
                let small = self.power_germ(large, &whole(-2))?;
                let inverse = self.power_germ(large, &whole(-1))?;
                let even = self.tail(Tail::SineIntegralEven, small)?;
                let odd = self.tail(Tail::SineIntegralOdd, small)?;
                let f = ctx.multiply(inverse, even)?;
                let g = ctx.multiply(small, odd)?;
                if named == Named::CosineIntegral {
                    return self.wave(large, constants::negate(ctx, g)?, f);
                }
                let mut waves = self.wave(
                    large,
                    constants::negate(ctx, f)?,
                    constants::negate(ctx, g)?,
                )?;
                waves.rest = ctx.add(
                    waves.rest,
                    constants::scaled(ctx, &constants::ratio(1, 2)?, pi)?,
                )?;
                let sign = constants::integer(ctx, i64::from(direction))?;
                self.scale_waves(&waves, sign)
            }
            _ => {
                let germ = self.read(e, memo)?;
                Ok(self.still(germ))
            }
        }
    }
}
