//! Oscillating functions: limits superior and inferior, and nonexistence of
//! a limit shown by two sequences.
//!
//! A real function is read as `G + Σ (Aⱼ·cos φⱼ + Bⱼ·sin φⱼ)`
//! ([`waves`]), where `G`, `Aⱼ`, `Bⱼ`, and the `φⱼ → +∞` are germs of a
//! Hardy field: on a tail they are continuous, and `φⱼ` is monotone. Then,
//! with `aⱼ`, `bⱼ`, and `g` the limits:
//!
//! - if all `Aⱼ, Bⱼ → 0`, the limit is that of `G`;
//! - with bounded amplitudes and one wave, or waves whose phases have
//!   different growth, the limit points are exactly the interval
//!   `[g - S, g + S]`, `S = Σ √(aⱼ² + bⱼ²)`. The bound is the
//!   Cauchy-Schwarz inequality. It is attained: each phase passes every
//!   angle again and again, and when `φ₁ = o(φ₂)`, also `φ₁′ = o(φ₂′)`
//!   (M. Rosenlicht, *Hardy fields*, 1983), so while `φ₂` runs through a
//!   period `φ₁` moves by `o(1)`, and all angles can be chosen at once;
//! - with unbounded amplitudes the same after division by the largest
//!   monomial: `|g| < S` gives limit points from `-∞` to `∞`, and `|g| > S`
//!   the limit `±∞`.
//!
//! Waves of one growth (`sin x + sin(√2·x)`, `sin x + sin 2x`) need more:
//! Kronecker's theorem, or the extrema of a trigonometric polynomial. They
//! are left undecided.

mod waves;

use std::cmp::Ordering;

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, IdMap, NodeView, StandardDomain};
use verin_rewriting::substitute_exact;

use super::constants::{self, Zero, whole};
use super::engine::Engine;
use super::read::Tendency;
use super::scale::Monomial;
use super::{Approach, inverse_path, path, stopped};
use crate::limit::conditions::symbol_in;
use crate::limit::outcome::{Evidence, Outcome, Stop, attempt, is_real};
use crate::series::requirements::not_zero;
use waves::Wave;

pub(super) use waves::oscillates;

/// Why [`waves`] can't read `log(2 + sin(1/x))`, though nothing in it
/// oscillates near infinity.
const INSIDE: &str = "an oscillating part inside another function";

/// The angles of one wave along a sequence, by their cosine and sine.
#[derive(Clone, Debug)]
pub struct Angle {
    /// The phase as a function of `x`, tending to `+∞`.
    pub phase: Expr,
    /// The limits of the amplitudes of its cosine and sine, after division
    /// by the largest amplitude where that is unbounded.
    pub amplitudes: (Expr, Expr),
    pub cosine: Expr,
    pub sine: Expr,
}

/// Two sequences `xₙ` approach the point with `φⱼ(xₙ) → θⱼ` modulo `2π`:
/// along the first the function tends to its limit superior, and along the
/// second, with all angles turned by `π`, to its limit inferior.
#[derive(Clone, Debug)]
pub struct Witness {
    /// The limit of the part without waves, scaled as the amplitudes are.
    pub center: Expr,
    /// The phases from the slowest to the fastest.
    pub angles: Vec<Angle>,
    /// Whether the amplitudes were divided by an unbounded monomial: the
    /// values then tend to the signs of the sums times infinity.
    pub unbounded: bool,
}

#[derive(Clone, Debug)]
pub struct LimitPoints {
    /// The limit superior, and inferior; an infinity is a value here. All
    /// numbers between them are limit points too.
    pub superior: Expr,
    pub inferior: Expr,
    pub conditions: Vec<Expr>,
    /// `None` when the two agree, and there is a limit.
    pub witness: Option<Witness>,
}

#[derive(Clone, Debug)]
pub enum LimitPointsAnswer {
    Found(Box<LimitPoints>),
    Undecided { reason: String },
}

/// The limits superior and inferior of the real function `e`.
pub fn limit_points(
    ctx: &Ctx<'_>,
    e: Expr,
    variable: Expr,
    approach: Approach,
) -> Result<LimitPointsAnswer, Error> {
    if !matches!(ctx.view(variable)?, NodeView::Symbol(_)) {
        return Err(crate::invalid(
            "variable",
            "limit points are taken in a symbol, such as Symbol(\"x\")",
        ));
    }
    let y = symbol_in(ctx, "PositiveReals", super::VARIABLE)?;
    let mut engine = Engine::new(ctx, y)?;
    match points_in_variable(&mut engine, e, variable, approach) {
        Ok(points) => Ok(LimitPointsAnswer::Found(Box::new(points))),
        Err(stop) => match stopped(ctx, stop, engine.reason)? {
            super::Answer::Incomplete { reason } => Ok(LimitPointsAnswer::Undecided { reason }),
            _ => Ok(LimitPointsAnswer::Undecided {
                reason: "undecided".into(),
            }),
        },
    }
}

fn points_in_variable(
    engine: &mut Engine<'_, '_>,
    e: Expr,
    variable: Expr,
    approach: Approach,
) -> Result<LimitPoints, Stop> {
    let ctx = engine.ctx;
    let y = engine.scale.y;
    let path = path(ctx, approach, y)?;
    let Some(f) = attempt(substitute_exact(ctx, e, &[(variable, path)]))? else {
        return engine.undecided("the function is not defined along the path");
    };
    let found = points(engine, f)?;
    // The values at the integers alone may have other limit points.
    if found.witness.is_some()
        && ctx
            .facts(variable)?
            .domain
            .standard
            .contains(StandardDomain::INTEGERS)
    {
        return engine.undecided("the limit points of a sequence");
    }
    let to_x = inverse_path(ctx, approach, variable)?;
    in_variable(engine, found, y, to_x).map_err(Stop::from)
}

/// The phases of `points` as functions of the original variable.
fn in_variable(
    engine: &Engine<'_, '_>,
    mut points: LimitPoints,
    y: Expr,
    to_x: Expr,
) -> Result<LimitPoints, Error> {
    let ctx = engine.ctx;
    let definitions = engine.scale.definitions(ctx)?;
    if let Some(witness) = &mut points.witness {
        for angle in &mut witness.angles {
            let in_y = engine.scale.defined(ctx, angle.phase, &definitions)?;
            angle.phase = if to_x == y {
                in_y
            } else {
                constants::unguarded(ctx, substitute_exact(ctx, in_y, &[(y, to_x)])?)?
            };
        }
    }
    Ok(points)
}

/// The same for the limit operation: a limit, or its nonexistence. `None`
/// where nothing might oscillate after all.
pub(super) fn limit_at_top(
    ctx: &Ctx<'_>,
    f: Expr,
    y: Expr,
) -> Result<Option<(Outcome, Vec<Expr>)>, Stop> {
    let mut engine = Engine::for_limit(ctx, y)?;
    let found = match points(&mut engine, f) {
        Err(Stop::Undecided) if engine.reason == Some(INSIDE) => return Ok(None),
        found => found?,
    };
    let outcome = if found.witness.is_some() {
        Outcome::NoLimit(Evidence::Oscillation {
            low: found.inferior,
            high: found.superior,
        })
    } else if constants_infinity(ctx, 1)? == found.superior {
        Outcome::PositiveInfinity
    } else if constants_infinity(ctx, -1)? == found.superior {
        Outcome::NegativeInfinity
    } else {
        Outcome::Value(found.superior)
    };
    Ok(Some((outcome, found.conditions)))
}

fn constants_infinity(ctx: &Ctx<'_>, sign: i8) -> Result<Expr, Error> {
    let infinity = if sign > 0 {
        F::Infinity
    } else {
        F::NegativeInfinity
    };
    ctx.construct_builtin(infinity, &[])
}

fn points(engine: &mut Engine<'_, '_>, f: Expr) -> Result<LimitPoints, Stop> {
    let ctx = engine.ctx;
    let waves = engine.waves(f, &mut IdMap::default())?;
    if !is_real(ctx, f)? {
        let mut real = engine.is_real_germ(waves.rest)?;
        for wave in &waves.waves {
            real = real && engine.is_real_germ(wave.cosine)? && engine.is_real_germ(wave.sine)?;
        }
        if !real {
            return engine.undecided("limits superior and inferior of a function that is not real");
        }
    }
    // The largest amplitude; 1 when all are bounded.
    let mut largest = Monomial::default();
    let mut vanishing = true;
    for wave in &waves.waves {
        for amplitude in [wave.cosine, wave.sine] {
            if let Some(term) = engine.dominant(amplitude)? {
                vanishing &= term.monomial.growth() < 0;
                if engine.scale.compare(&term.monomial, &largest) == Ordering::Greater {
                    largest = term.monomial;
                }
            }
        }
    }
    if vanishing {
        let limit = match engine.tendency(waves.rest)? {
            Tendency::Finite(value) => value,
            Tendency::Infinite(sign) => constants_infinity(ctx, sign)?,
        };
        return Ok(single(engine, limit));
    }
    let unbounded = !largest.is_one();
    let size = largest.to_expr(ctx)?;
    let inverse = constants::reciprocal(ctx, size)?;
    let center = match engine.tendency(ctx.multiply(waves.rest, inverse)?)? {
        Tendency::Finite(value) => value,
        // The waves are O of this monomial, and the rest is larger.
        Tendency::Infinite(sign) => {
            let limit = constants_infinity(ctx, sign)?;
            return Ok(single(engine, limit));
        }
    };
    let mut angles = Vec::new();
    let mut radii = Vec::new();
    for wave in &waves.waves {
        let Some((angle, radius)) = angle(engine, wave, inverse)? else {
            continue;
        };
        radii.push(radius);
        angles.push(angle);
    }
    let radius = constants::add(ctx, &radii)?;
    let above = ctx.add(center, radius)?;
    let below = constants::subtract(ctx, center, radius)?;
    if unbounded {
        // Cauchy-Schwarz needs nothing of the phases.
        let (high, low) = (
            engine.sign_of_constant(above)?,
            engine.sign_of_constant(below)?,
        );
        if high < 0 || low > 0 {
            let limit = constants_infinity(ctx, if low > 0 { 1 } else { -1 })?;
            return Ok(single(engine, limit));
        }
        if high == 0 || low == 0 {
            return engine.undecided("the waves and the rest have the same size");
        }
    }
    let angles = separated(engine, angles)?;
    let (superior, inferior) = if unbounded {
        (constants_infinity(ctx, 1)?, constants_infinity(ctx, -1)?)
    } else {
        (above, below)
    };
    Ok(LimitPoints {
        superior,
        inferior,
        conditions: std::mem::take(&mut engine.conditions),
        witness: Some(Witness {
            center,
            angles,
            unbounded,
        }),
    })
}

fn single(engine: &mut Engine<'_, '_>, limit: Expr) -> LimitPoints {
    LimitPoints {
        superior: limit,
        inferior: limit,
        conditions: std::mem::take(&mut engine.conditions),
        witness: None,
    }
}

/// The angle at which `a·cos θ + b·sin θ` is largest, and that value
/// `√(a² + b²)`, with `a`, `b` the limits of the amplitudes times `inverse`;
/// `None` for a wave that dies out.
fn angle(
    engine: &mut Engine<'_, '_>,
    wave: &Wave,
    inverse: Expr,
) -> Result<Option<(Angle, Expr)>, Stop> {
    let ctx = engine.ctx;
    let mut limits = [constants::integer(ctx, 0)?; 2];
    for (limit, amplitude) in limits.iter_mut().zip([wave.cosine, wave.sine]) {
        let scaled = ctx.multiply(amplitude, inverse)?;
        // Bounded by the choice of the largest monomial.
        if let Some(term) = engine.dominant(scaled)?
            && term.monomial.growth() >= 0
        {
            *limit = term.coefficient;
        }
    }
    let [a, b] = limits;
    if !is_real(ctx, a)? || !is_real(ctx, b)? {
        return engine.undecided("an amplitude that is not real");
    }
    // The wave stays where one of the two doesn't vanish: a² + b² ≠ 0.
    let (of_a, of_b) = (constants::zero(ctx, a)?, constants::zero(ctx, b)?);
    let square = |e: Expr| constants::power(ctx, e, &whole(2));
    let squares = ctx.add(square(a)?, square(b)?)?;
    let needed = match (of_a, of_b) {
        (Zero::Yes, Zero::Yes) => return Ok(None),
        (Zero::No, _) | (_, Zero::No) => None,
        (Zero::Where, Zero::Yes) => Some(a),
        (Zero::Yes, Zero::Where) => Some(b),
        _ => match constants::zero(ctx, squares)? {
            Zero::Yes => return Ok(None),
            Zero::No => None,
            Zero::Where => Some(squares),
            Zero::Unknown => {
                return engine.undecided("an amplitude could not be told from zero");
            }
        },
    };
    if let Some(needed) = needed {
        engine.condition(not_zero(ctx, needed)?);
    }
    let radius = constants::square_root(ctx, squares)?;
    let radius = constants::unguarded(ctx, radius)?;
    let down = constants::reciprocal(ctx, radius)?;
    Ok(Some((
        Angle {
            phase: wave.phase,
            amplitudes: (a, b),
            cosine: constants::unguarded(ctx, ctx.multiply(a, down)?)?,
            sine: constants::unguarded(ctx, ctx.multiply(b, down)?)?,
        },
        radius,
    )))
}

/// The angles from the slowest phase to the fastest, if all have different
/// growth.
fn separated(engine: &mut Engine<'_, '_>, angles: Vec<Angle>) -> Result<Vec<Angle>, Stop> {
    let mut ordered: Vec<(Monomial, Angle)> = Vec::with_capacity(angles.len());
    for angle in angles {
        let Some(term) = engine.leading(angle.phase)? else {
            return engine.undecided("a phase that is zero");
        };
        let mut position = ordered.len();
        for (index, (known, _)) in ordered.iter().enumerate() {
            match engine.scale.compare(&term.monomial, known) {
                Ordering::Less => {
                    position = index;
                    break;
                }
                Ordering::Equal => {
                    return engine
                        .undecided("several waves whose phases grow alike (sin(x) + sin(2·x))");
                }
                Ordering::Greater => {}
            }
        }
        ordered.insert(position, (term.monomial, angle));
    }
    Ok(ordered.into_iter().map(|(_, angle)| angle).collect())
}

/// Checks a witness of nonexistence without the function's expansion: the
/// angles are angles, and along the two sequences the sums are the two
/// claimed values, which differ. What remains to be trusted are the limits
/// of the amplitudes and the growth of the phases, each a claim that
/// [`super::check`] can read.
///
/// In Lean: `Tendsto` along two filters with different limits
/// (`tendsto_nhds_unique`), the sequences from the intermediate value
/// theorem on a tail (`Verin.Rules.limitOscillation` is the case of one
/// sine).
pub fn verify(ctx: &Ctx<'_>, points: &LimitPoints) -> Result<bool, Error> {
    match verify_sums(ctx, points) {
        Ok(holds) => Ok(holds),
        Err(Stop::Error(error)) => Err(error),
        Err(_) => Ok(false),
    }
}

fn verify_sums(ctx: &Ctx<'_>, points: &LimitPoints) -> Result<bool, Stop> {
    let Some(witness) = &points.witness else {
        return Ok(points.superior == points.inferior);
    };
    let mut up = vec![witness.center];
    let mut down = vec![witness.center];
    for angle in &witness.angles {
        let square = |e: Expr| constants::power(ctx, e, &whole(2));
        let norm = constants::add(
            ctx,
            &[
                square(angle.cosine)?,
                square(angle.sine)?,
                constants::integer(ctx, -1)?,
            ],
        )?;
        if constants::zero(ctx, norm)? != Zero::Yes {
            return Ok(false);
        }
        let (a, b) = angle.amplitudes;
        for (amplitude, part) in [(a, angle.cosine), (b, angle.sine)] {
            let term = ctx.multiply(amplitude, part)?;
            up.push(term);
            down.push(constants::negate(ctx, term)?);
        }
    }
    let up = constants::add(ctx, &up)?;
    let down = constants::add(ctx, &down)?;
    if witness.unbounded {
        let signs = (
            crate::limit::outcome::constant_sign(ctx, up)?,
            crate::limit::outcome::constant_sign(ctx, down)?,
        );
        return Ok(signs == (1, -1)
            && points.superior == constants_infinity(ctx, 1)?
            && points.inferior == constants_infinity(ctx, -1)?);
    }
    let same = |a: Expr, b: Expr| -> Result<bool, Stop> {
        Ok(constants::zero(ctx, constants::subtract(ctx, a, b)?)? == Zero::Yes)
    };
    let difference = constants::subtract(ctx, up, down)?;
    Ok(same(up, points.superior)?
        && same(down, points.inferior)?
        && matches!(constants::zero(ctx, difference)?, Zero::No | Zero::Where))
}
