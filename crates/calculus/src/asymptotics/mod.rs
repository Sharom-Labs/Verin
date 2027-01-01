//! Asymptotic expansions beyond power series: functions built with `exp`,
//! `log`, powers, and special functions, expanded in a scale of comparable
//! functions, with an explicit remainder.
//!
//! [`asymptotic_expansion`] writes `f(x)`, as `x` approaches a point along
//! the reals, as `c₁·m₁ + … + c_k·m_k + R`, where each `mᵢ` is a product of
//! rational powers of functions like `log x`, `x`, `exp(x)`, or
//! `exp(x·log x - x)`, each `mᵢ₊₁ = o(mᵢ)`, and the remainder `R` is zero,
//! `O(m)` for a stated `m = o(m_k)`, or `o(m_k)`.
//!
//! - [`scale`]: the comparable functions; [`read`]: a function as an
//!   expression in them; [`special`] and [`tails`]: special functions.
//! - [`level`], [`engine`], [`atoms`], [`flat`]: the multiseries algorithm, a
//!   generalization of Gruntz's, with exact coefficients and explicit
//!   "undecided" answers of its zero tests ([`constants`]).
//! - [`check`]: a reader of the certificate by plain truncated arithmetic.
//! - [`oscillation`]: limits superior and inferior of what oscillates.
//! - [`integrals`]: integrals that depend on a large parameter.
//!
//! Sources: D. Richardson, B. Salvy, J. Shackell, and J. van der Hoeven,
//! *Asymptotic expansions of exp-log functions*, ISSAC 1996; D. Gruntz, *On
//! computing limits in a symbolic manipulation system*, ETH Zürich 1996;
//! J. van der Hoeven, *Transseries and Real Differential Algebra*, 2006.
//!
//! Nothing here is public yet; docs/design/asymptotics.md proposes an
//! interface.

mod atoms;
pub mod check;
mod constants;
mod engine;
mod flat;
pub mod integrals;
mod level;
pub mod oscillation;
mod read;
mod scale;
mod special;
mod tails;

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, IdMap, NodeView, Rational};
use verin_rewriting::substitute_exact;

use crate::limit::conditions::symbol_in;
use crate::limit::outcome::{Outcome, Stop, attempt, is_fatal};
use engine::Engine;
use flat::{Coefficients, Term};
pub use special::Use;

/// Terms that may be asked for.
pub const LARGEST_COUNT: usize = 100;
/// The index of the fresh symbol for the variable tending to `+∞`.
const VARIABLE: u32 = 399;

/// How the variable moves, along the reals.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Approach {
    Infinity,
    NegativeInfinity,
    /// To a finite real point from above.
    FromRight(Expr),
    /// To a finite real point from below.
    FromLeft(Expr),
}

/// One element of the scale: a positive function of `x` that tends to `+∞`.
#[derive(Clone, Debug)]
pub struct ScaleElement {
    /// The symbol that stands for it in a [`Certificate`].
    pub symbol: Expr,
    /// The function of `x`.
    pub function: Expr,
}

/// `coefficient·monomial`, both in `x`.
#[derive(Clone, Debug)]
pub struct ExpansionTerm {
    pub coefficient: Expr,
    pub monomial: Expr,
}

/// What an expansion leaves out.
#[derive(Clone, Debug, PartialEq)]
pub enum Remainder {
    /// Nothing: the sum is the function.
    Zero,
    /// `O(m)`, with `m` of smaller order than every term.
    BigO(Expr),
    /// `o(m)`, with `m` the last term's monomial: no more could be found.
    LittleO(Expr),
}

#[derive(Clone, Debug)]
pub struct Expansion {
    /// From the slowest to the fastest, only those that are needed.
    pub scale: Vec<ScaleElement>,
    /// From the largest to the smallest. The leading coefficient is proved
    /// nonzero under `conditions`; a later one with a parameter in it may
    /// vanish, which the statement allows.
    pub terms: Vec<ExpansionTerm>,
    pub remainder: Remainder,
    /// On the parameters: the expansion is claimed where all of these hold.
    pub conditions: Vec<Expr>,
    /// The series of special functions it rests on, with their sectors.
    pub special_functions: Vec<Use>,
    pub certificate: Certificate,
}

/// The statement in the scale's symbols, as [`check::verify`] reads it.
#[derive(Clone, Debug)]
pub struct Certificate {
    /// The variable of the statement, a positive real tending to `+∞`.
    pub variable: Expr,
    /// The function of that variable.
    pub function: Expr,
    /// Each element with its logarithm, from the slowest to the fastest;
    /// `None` where the logarithm is beyond the scale, or not a finite sum
    /// of monomials.
    pub elements: Vec<(Expr, Option<Expr>)>,
    /// Coefficients and the exponents of their monomials.
    pub terms: Vec<(Expr, Vec<(Expr, Rational)>)>,
    /// The exponents of the remainder's monomial, `None` for no remainder.
    pub remainder: Option<Vec<(Expr, Rational)>>,
    /// Whether the remainder is `o` of that monomial, which is then the last
    /// term's, and not `O` of it.
    pub smaller_than_last: bool,
}

#[derive(Clone, Debug)]
pub enum Answer {
    /// All terms that were asked for, or an exact finite expansion.
    Complete(Box<Expansion>),
    /// Fewer terms, each still true.
    Partial {
        expansion: Box<Expansion>,
        reason: String,
    },
    Incomplete {
        reason: String,
    },
}

/// The first `count` terms of `e` as `variable` moves as `approach` says.
///
/// `e` is read along real values of `variable` only.
pub fn asymptotic_expansion(
    ctx: &Ctx<'_>,
    e: Expr,
    variable: Expr,
    approach: Approach,
    count: usize,
) -> Result<Answer, Error> {
    if !matches!(ctx.view(variable)?, NodeView::Symbol(_)) {
        return Err(crate::invalid(
            "variable",
            "an asymptotic expansion is taken in a symbol, such as Symbol(\"x\")",
        ));
    }
    if count == 0 || count > LARGEST_COUNT {
        return Err(crate::invalid(
            "terms",
            format!("the number of terms must be from 1 to {LARGEST_COUNT}"),
        ));
    }
    let y = symbol_in(ctx, "PositiveReals", VARIABLE)?;
    let path = path(ctx, approach, y)?;
    let f = match attempt(substitute_exact(ctx, e, &[(variable, path)])) {
        Ok(Some(f)) => f,
        Ok(None) => {
            return Ok(Answer::Incomplete {
                reason: "the function is not defined along the path".into(),
            });
        }
        Err(stop) => return stopped(ctx, stop, None),
    };
    let mut engine = Engine::new(ctx, y)?;
    match expansion(&mut engine, f, variable, approach, count) {
        Ok(answer) => Ok(answer),
        Err(stop) => stopped(ctx, stop, engine.reason),
    }
}

fn stopped(ctx: &Ctx<'_>, stop: Stop, reason: Option<&'static str>) -> Result<Answer, Error> {
    let reason = match stop {
        Stop::Error(error) if is_fatal(&error) => return Err(error),
        Stop::Error(error) => error.message,
        Stop::NeedsSign(parameter) => {
            let name = match ctx.view(parameter)? {
                NodeView::Symbol(id) => ctx.symbol_definition(id)?.name.to_string(),
                _ => "a parameter".to_string(),
            };
            format!("the expansion depends on the sign of {name}")
        }
        Stop::Undecided => reason
            .unwrap_or("a zero test or a comparison is undecided")
            .to_string(),
    };
    Ok(Answer::Incomplete { reason })
}

/// `x` in terms of `y → +∞`.
fn path(ctx: &Ctx<'_>, approach: Approach, y: Expr) -> Result<Expr, Error> {
    Ok(match approach {
        Approach::Infinity => y,
        Approach::NegativeInfinity => constants::negate(ctx, y)?,
        Approach::FromRight(a) => ctx.add(a, constants::reciprocal(ctx, y)?)?,
        Approach::FromLeft(a) => constants::subtract(ctx, a, constants::reciprocal(ctx, y)?)?,
    })
}

/// `y` in terms of `x`.
fn inverse_path(ctx: &Ctx<'_>, approach: Approach, x: Expr) -> Result<Expr, Error> {
    Ok(match approach {
        Approach::Infinity => x,
        Approach::NegativeInfinity => constants::negate(ctx, x)?,
        Approach::FromRight(a) => constants::reciprocal(ctx, constants::subtract(ctx, x, a)?)?,
        Approach::FromLeft(a) => constants::reciprocal(ctx, constants::subtract(ctx, a, x)?)?,
    })
}

fn expansion(
    engine: &mut Engine<'_, '_>,
    f: Expr,
    variable: Expr,
    approach: Approach,
    count: usize,
) -> Result<Answer, Stop> {
    let ctx = engine.ctx;
    let y = engine.scale.y;
    let germ = engine.read(f, &mut IdMap::default())?;
    // The leading term is proved to be one; what follows need not be.
    if engine.leading(germ)?.is_none() {
        return Ok(Answer::Complete(Box::new(Expansion {
            scale: Vec::new(),
            terms: Vec::new(),
            remainder: Remainder::Zero,
            conditions: std::mem::take(&mut engine.conditions),
            special_functions: std::mem::take(&mut engine.used),
            certificate: certificate(engine, f, &[], None, false),
        })));
    }
    // One more term than asked for gives the remainder.
    let mut flat = engine.flat(germ, count + 1, Coefficients::AsTheyAre)?;
    let next = (flat.terms.len() > count)
        .then(|| flat.terms.pop())
        .flatten();
    let definitions = engine.scale.definitions(ctx)?;
    let to_x = inverse_path(ctx, approach, variable)?;
    let in_x = |engine: &Engine<'_, '_>, e: Expr| -> Result<Expr, Error> {
        let in_y = engine.scale.defined(ctx, e, &definitions)?;
        if to_x == y {
            return Ok(in_y);
        }
        constants::unguarded(ctx, substitute_exact(ctx, in_y, &[(y, to_x)])?)
    };
    let mut terms = Vec::with_capacity(flat.terms.len());
    for term in &flat.terms {
        terms.push(ExpansionTerm {
            coefficient: term.coefficient,
            monomial: in_x(engine, term.monomial.to_expr(ctx)?)?,
        });
    }
    let (remainder, bound, whole_answer) = match (&next, flat.exact) {
        (Some(next), _) => (
            Remainder::BigO(in_x(engine, next.monomial.to_expr(ctx)?)?),
            Some(next),
            true,
        ),
        (None, true) => (Remainder::Zero, None, true),
        (None, false) => {
            let last = flat.terms.last();
            let monomial = match last {
                Some(last) => last.monomial.to_expr(ctx)?,
                None => return Err(Stop::Undecided),
            };
            (Remainder::LittleO(in_x(engine, monomial)?), last, false)
        }
    };
    let certificate = certificate(engine, f, &flat.terms, bound, !whole_answer);
    let used: Vec<Expr> = certificate
        .terms
        .iter()
        .map(|(_, monomial)| monomial)
        .chain(certificate.remainder.iter())
        .flat_map(|monomial| monomial.iter().map(|(symbol, _)| *symbol))
        .collect();
    let mut scale = Vec::new();
    for &(symbol, _) in &definitions {
        if used.contains(&symbol) {
            scale.push(ScaleElement {
                symbol,
                function: in_x(engine, symbol)?,
            });
        }
    }
    let expansion = Box::new(Expansion {
        scale,
        terms,
        remainder,
        conditions: std::mem::take(&mut engine.conditions),
        special_functions: std::mem::take(&mut engine.used),
        certificate,
    });
    Ok(if whole_answer {
        Answer::Complete(expansion)
    } else {
        Answer::Partial {
            expansion,
            reason: engine
                .reason
                .unwrap_or("later terms cancel further than the expansion was carried")
                .to_string(),
        }
    })
}

fn certificate(
    engine: &Engine<'_, '_>,
    function: Expr,
    terms: &[Term],
    bound: Option<&Term>,
    smaller_than_last: bool,
) -> Certificate {
    Certificate {
        variable: engine.scale.y,
        function,
        elements: engine
            .scale
            .elements
            .iter()
            .map(|element| (element.symbol, element.logarithm.filter(|_| element.finite)))
            .collect(),
        terms: terms
            .iter()
            .map(|term| (term.coefficient, term.monomial.0.clone()))
            .collect(),
        remainder: bound.map(|term| term.monomial.0.clone()),
        smaller_than_last,
    }
}

/// The limit of `f` as `y → +∞`, from its leading term, with the conditions
/// on the parameters: for the limit operation, where its own methods have
/// not decided.
pub(crate) fn limit_at_top(ctx: &Ctx<'_>, f: Expr, y: Expr) -> Result<(Outcome, Vec<Expr>), Stop> {
    let mut engine = Engine::new(ctx, y)?;
    let germ = engine.read(f, &mut IdMap::default())?;
    // Without an infinite term the limit is the coefficient of 1, whether or
    // not that is zero: no condition on it is needed.
    let first = engine.flat(germ, 1, Coefficients::AsTheyAre);
    if let Some(flat) = crate::limit::outcome::soften(first)? {
        let limit = match flat.terms.first() {
            Some(term) if term.monomial.growth() == 0 => Some(term.coefficient),
            Some(term) if term.monomial.growth() < 0 => Some(constants::integer(ctx, 0)?),
            None if flat.exact => Some(constants::integer(ctx, 0)?),
            _ => None,
        };
        if let Some(limit) = limit {
            return Ok((Outcome::Value(limit), engine.conditions));
        }
    }
    let outcome = match engine.leading(germ)? {
        None => Outcome::Value(constants::integer(ctx, 0)?),
        Some(term) => match term.monomial.growth() {
            0 => Outcome::Value(term.coefficient),
            1 => Outcome::infinite(engine.sign_of_constant(term.coefficient)?),
            _ => Outcome::Value(constants::integer(ctx, 0)?),
        },
    };
    Ok((outcome, engine.conditions))
}

/// Whether `e` is a call of the built-in `function`, and its arguments.
pub(crate) fn arguments_of<'w>(
    ctx: &Ctx<'w>,
    e: Expr,
    function: F,
) -> Result<Option<&'w [Expr]>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function: found,
            arguments,
        } if found == function.id() => Some(arguments),
        _ => None,
    })
}
