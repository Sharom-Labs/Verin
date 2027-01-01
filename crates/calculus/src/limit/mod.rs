//! `limit`: the limit of an expression as a variable approaches a point,
//! from one side or both, at finite points and at `±∞`.
//!
//! Methods, cheapest first ([`compute`]):
//!
//! 1. [`continuity`]: where the expression is continuous at a finite point
//!    (read from its syntax with the branch-cut guards), its value there.
//! 2. [`expansion`]: the leading term of a Taylor, Laurent, Puiseux, or
//!    log-series expansion (rational and algebraic functions, poles, branch
//!    points; at `±∞` in powers of `1/x`).
//! 3. [`gruntz`]: Gruntz's algorithm for exp-log functions at `+∞`;
//!    one-sided limits at a finite point `a` become limits at `+∞` by
//!    `x = a ± 1/y`, and `-∞` by `x = -y`.
//!
//! The answer is a value (finite, `±∞`, `complex_infinity`), a piecewise
//! value when a real parameter's sign decides it ([`operation`]), the
//! value `no_limit(...)` when nonexistence is proved (one-sided limits that
//! differ, or `sin`/`cos` of an argument tending to `±∞`), or the
//! unevaluated `limit(...)` when no method decides it.

mod admissible;
mod bounded;
pub(crate) mod conditions;
pub(crate) mod continuity;
pub(crate) mod enclosure;
pub(crate) mod expansion;
pub(crate) mod gruntz;
pub(crate) mod heads;
pub(crate) mod operation;
pub(crate) mod outcome;
mod special_functions;

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, IdMap, Integer, NodeView};
use verin_rewriting::substitute_exact;

use crate::derivative::dependence::Dependence;
use crate::series::point::{Place, Point, Side};
use outcome::{Evidence, Outcome, Stop, attempt, soften};

/// One limit problem.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Problem {
    pub(crate) variable: Expr,
    pub(crate) point: Point,
    pub(crate) side: Side,
    /// The variable is real by its facts: two-sided means along the reals.
    pub(crate) real_variable: bool,
    /// The variable is an integer: the limit of a sequence.
    pub(crate) sequence: bool,
}

/// What [`compute`] found: an outcome valid where `conditions` hold.
#[derive(Clone, Debug)]
pub(crate) struct Answer {
    pub(crate) outcome: Outcome,
    pub(crate) conditions: Vec<Expr>,
    /// Rule theorems the steps cite.
    pub(crate) cites: Vec<&'static str>,
}

/// In place of a citation: a step that no theorem states. An answer with
/// such a step cites nothing, since the other theorems alone would look like
/// all that it rests on.
pub(crate) const NO_THEOREM: &str = "";

impl Answer {
    fn plain(outcome: Outcome) -> Answer {
        Answer {
            outcome,
            conditions: Vec::new(),
            cites: Vec::new(),
        }
    }
}

fn mentions(ctx: &Ctx<'_>, e: Expr, x: Expr) -> Result<bool, Error> {
    Dependence::new(ctx, vec![x])?.mentions(ctx, e, 0)
}

/// The limit of `e` (without guards of its own) for `problem`.
pub(crate) fn compute(ctx: &Ctx<'_>, e: Expr, problem: Problem) -> Result<Answer, Stop> {
    let x = problem.variable;
    if !mentions(ctx, e, x)? {
        return Ok(Answer::plain(Outcome::Value(e)));
    }
    let answer = match problem.point {
        Point::Finite(a) => {
            if let Some((value, conditions)) =
                continuity::continuous_value(ctx, e, x, a, problem.real_variable)?
            {
                return Ok(Answer {
                    outcome: Outcome::Value(value),
                    conditions,
                    cites: vec!["Verin.Rules.limitContinuous"],
                });
            }
            match problem.side {
                Side::Both => two_sided(ctx, e, problem, a)?,
                side => one_sided(ctx, e, problem, a, side)?,
            }
        }
        _ => at_infinity(ctx, e, problem)?,
    };
    let answer = conditions::settle(ctx, answer)?;
    if problem.sequence && matches!(answer.outcome, Outcome::NoLimit(_)) {
        // The function has no limit, but its values at the integers may.
        return Err(Stop::Undecided);
    }
    Ok(answer)
}

fn place(problem: Problem, point: Point, side: Side) -> Place {
    Place {
        variable: problem.variable,
        point,
        side,
    }
}

fn from_expansion(
    ctx: &Ctx<'_>,
    e: Expr,
    problem: Problem,
    place: Place,
) -> Result<Option<Answer>, Stop> {
    Ok(
        expansion::from_expansion(ctx, e, place, problem.real_variable)?.map(
            |(outcome, guards)| Answer {
                outcome,
                conditions: guards,
                cites: vec!["Verin.Rules.limitLeadingTerm"],
            },
        ),
    )
}

fn two_sided(ctx: &Ctx<'_>, e: Expr, problem: Problem, a: Expr) -> Result<Answer, Stop> {
    let both = place(problem, Point::Finite(a), Side::Both);
    if let Some(answer) = soften(from_expansion(ctx, e, problem, both))?.flatten() {
        return Ok(answer);
    }
    let left = soften(one_sided(ctx, e, problem, a, Side::Left));
    let left = match left {
        // The right side may ask for the sign without such a reservation.
        Err(Stop::MayNeedSign(parameter)) => {
            soften(one_sided(ctx, e, problem, a, Side::Right))?;
            return Err(Stop::MayNeedSign(parameter));
        }
        left => left?,
    };
    let right = soften(one_sided(ctx, e, problem, a, Side::Right))?;
    let (Some(left), Some(right)) = (left, right) else {
        return Err(Stop::Undecided);
    };
    let mut conditions = left.conditions.clone();
    for c in &right.conditions {
        if !conditions.contains(c) {
            conditions.push(*c);
        }
    }
    let mut cites = left.cites.clone();
    cites.extend(
        right
            .cites
            .iter()
            .copied()
            .filter(|c| !left.cites.contains(c)),
    );
    cites.push("Verin.Rules.limitTwoSided");
    let outcome = match (&left.outcome, &right.outcome) {
        (Outcome::NoLimit(evidence), _) | (_, Outcome::NoLimit(evidence)) => {
            Outcome::NoLimit(evidence.clone())
        }
        (Outcome::ComplexInfinity(_), Outcome::ComplexInfinity(_)) if problem.real_variable => {
            Outcome::ComplexInfinity(None)
        }
        (l, r) if l == r && problem.real_variable => l.clone(),
        (l, r) => {
            if !differ(ctx, l, r)? {
                return Err(Stop::Undecided);
            }
            cites.push("Verin.Rules.limitDifferentSides");
            if !problem.real_variable {
                cites.push("Verin.Rules.limitComplexRestriction");
            }
            let left = l.infinity_or_value(ctx)?.expect("not a no-limit");
            let right = r.infinity_or_value(ctx)?.expect("not a no-limit");
            Outcome::NoLimit(Evidence::OneSided { left, right })
        }
    };
    Ok(Answer {
        outcome,
        conditions,
        cites,
    })
}

/// Whether two outcomes are provably different values.
fn differ(ctx: &Ctx<'_>, a: &Outcome, b: &Outcome) -> Result<bool, Stop> {
    Ok(match (a, b) {
        (Outcome::Value(p), Outcome::Value(q)) => {
            let minus_one = ctx.integer(Integer::from_i64(-1))?;
            let difference = ctx.add(*p, ctx.multiply(minus_one, *q)?)?;
            ctx.facts(difference)?
                .bits
                .contains(verin_kernel::FactBits::NONZERO)
                || matches!(ctx.view(difference)?, NodeView::Integer(n) if n.signum() != 0)
                || matches!(ctx.view(difference)?, NodeView::Rational(q) if q.signum() != 0)
        }
        (Outcome::Value(_), _) | (_, Outcome::Value(_)) => true,
        // `complex_infinity` says nothing of the direction, so it can agree
        // with `±∞` unless the direction is known not to be real.
        (Outcome::ComplexInfinity(_), Outcome::ComplexInfinity(_)) => false,
        (Outcome::ComplexInfinity(direction), _) | (_, Outcome::ComplexInfinity(direction)) => {
            match direction {
                Some(c) => enclosure::off_real_line(ctx, *c)?,
                None => false,
            }
        }
        (p, q) => p != q,
    })
}

fn one_sided(
    ctx: &Ctx<'_>,
    e: Expr,
    problem: Problem,
    a: Expr,
    side: Side,
) -> Result<Answer, Stop> {
    if let Some(answer) = soften(from_expansion(
        ctx,
        e,
        problem,
        place(problem, Point::Finite(a), side),
    ))?
    .flatten()
    {
        return Ok(answer);
    }
    if let Some(answer) = soften(expansion::positive_power(
        ctx,
        e,
        place(problem, Point::Finite(a), side),
    ))?
    .flatten()
    {
        return Ok(answer);
    }
    // x = a + 1/y from the right, a - 1/y from the left, y → +∞.
    let y = gruntz::positive_symbol(ctx, 0)?;
    let substituted = path_to(ctx, Point::Finite(a), side, y)?;
    at_positive_infinity(ctx, e, problem.variable, substituted, y)
}

fn at_infinity(ctx: &Ctx<'_>, e: Expr, problem: Problem) -> Result<Answer, Stop> {
    let side = Side::Right;
    if let Some(answer) = soften(from_expansion(
        ctx,
        e,
        problem,
        place(problem, problem.point, side),
    ))?
    .flatten()
    {
        return Ok(answer);
    }
    let y = gruntz::positive_symbol(ctx, 0)?;
    let substituted = path_to(ctx, problem.point, side, y)?;
    at_positive_infinity(ctx, e, problem.variable, substituted, y)
}

/// The path to `point` from `side` in terms of `y → +∞`.
fn path_to(ctx: &Ctx<'_>, point: Point, side: Side, y: Expr) -> Result<Expr, Error> {
    let minus_one = ctx.integer(Integer::from_i64(-1))?;
    match point {
        Point::PositiveInfinity => Ok(y),
        Point::NegativeInfinity => ctx.multiply(minus_one, y),
        Point::Finite(a) => {
            let mut offset = ctx.power(y, minus_one)?;
            if side == Side::Left {
                offset = ctx.multiply(minus_one, offset)?;
            }
            ctx.add(a, offset)
        }
    }
}

/// The limit of `e` with `x` replaced by `substituted`, as `y → +∞`.
fn at_positive_infinity(
    ctx: &Ctx<'_>,
    e: Expr,
    x: Expr,
    substituted: Expr,
    y: Expr,
) -> Result<Answer, Stop> {
    let Some(f) = attempt(substitute_exact(ctx, e, &[(x, substituted)]))? else {
        return Err(Stop::Undecided);
    };
    let f = exponentials(ctx, f, y)?;
    let omega = gruntz::positive_symbol(ctx, 1)?;
    let mut method = gruntz::Gruntz::new(ctx, y, omega)?;
    // A sine never tends to an infinity, so the growth of its argument
    // decides first.
    if let Some(answer) = soften(oscillation(&mut method, f))? {
        return Ok(answer);
    }
    if let Some(mut answer) = special_functions::at_top(&mut method, f)? {
        answer.conditions.append(&mut method.conditions);
        return Ok(answer);
    }
    match soften(method.limit(f))? {
        Some(outcome) => Ok(from_gruntz(outcome, method)),
        None => {
            if let Some(answer) = by_growth(ctx, f, y, omega)? {
                return Ok(answer);
            }
            // A bounded-factor proof is a fallback, not a scan of every
            // product the ordinary methods can already decide. Use a new
            // scale search so the failed search cannot exhaust its budget.
            if let Some(amplitude) = attempt(bounded::amplitude(ctx, f, y))?.flatten() {
                let mut squeeze = gruntz::Gruntz::new(ctx, y, omega)?;
                if let Some(Outcome::Value(value)) = soften(squeeze.limit(amplitude))?
                    && matches!(ctx.view(value)?, NodeView::Integer(n) if n.is_zero())
                {
                    let mut cites = squeeze.cites;
                    cites.push("Verin.Rules.limitBoundedProduct");
                    return Ok(Answer {
                        outcome: Outcome::Value(value),
                        conditions: squeeze.conditions,
                        cites,
                    });
                }
            }
            beyond_leading_terms(ctx, f, y).map_err(|stop| match stop {
                Stop::NeedsSign(parameter) => Stop::MayNeedSign(parameter),
                stop => stop,
            })
        }
    }
}

/// The limit from an expansion in a scale of comparable functions, which
/// has more than the leading terms of special functions and keeps them when
/// they cancel (`Γ(x + 1/2)/Γ(x) - √x → 0`), and nonexistence from the limits
/// superior and inferior of an oscillating function. No theorem in the Lean
/// library says either.
fn beyond_leading_terms(ctx: &Ctx<'_>, f: Expr, y: Expr) -> Result<Answer, Stop> {
    let (outcome, conditions) = crate::asymptotics::limit_at_top(ctx, f, y)?;
    Ok(Answer {
        outcome,
        conditions,
        cites: vec![NO_THEOREM],
    })
}

fn from_gruntz(outcome: Outcome, method: gruntz::Gruntz<'_, '_>) -> Answer {
    let mut cites = method.cites;
    cites.push("Verin.Rules.limitGruntz");
    Answer {
        outcome,
        conditions: method.conditions,
        cites,
    }
}

/// The limit of `f` in an exact form that Gruntz's algorithm can compare
/// (hyperbolic functions written as exponentials, ...), or of an exp-log
/// function asymptotically equivalent to it: for functions that grow or
/// decay as exponentials without being written as one.
fn by_growth(ctx: &Ctx<'_>, f: Expr, y: Expr, omega: Expr) -> Result<Option<Answer>, Stop> {
    let mut method = gruntz::Gruntz::new(ctx, y, omega)?;
    if !method.mentions_named(f)? {
        return Ok(None);
    }
    let written = method.exact_form(f)?;
    if written != f
        && let Some(outcome) = soften(method.limit(written))?
    {
        return Ok(Some(from_gruntz(outcome, method)));
    }
    if let Some(equivalent) = soften(method.equivalent(written))?.flatten()
        && equivalent != written
        && let Some(outcome) = soften(method.limit(equivalent))?
    {
        return Ok(Some(from_gruntz(outcome, method)));
    }
    Ok(None)
}

/// `sin(u)` or `cos(u)` with `u → ±∞` along the reals takes every value in
/// `[-1, 1]` arbitrarily far out (a continuous `u` passes every multiple
/// of `π/2`), so it has no limit.
fn oscillation(method: &mut gruntz::Gruntz<'_, '_>, f: Expr) -> Result<Answer, Stop> {
    let ctx = method.ctx;
    if let NodeView::Call {
        function,
        arguments: [u],
    } = ctx.view(f)?
        && (function == BuiltinFunction::Sin.id() || function == BuiltinFunction::Cos.id())
        && outcome::is_real(ctx, *u)?
        && exp_log(ctx, *u)?
        && matches!(
            method.limit(*u)?,
            Outcome::PositiveInfinity | Outcome::NegativeInfinity
        )
    {
        let low = ctx.integer(Integer::from_i64(-1))?;
        let high = ctx.integer(Integer::ONE)?;
        return Ok(Answer {
            outcome: Outcome::NoLimit(Evidence::Oscillation { low, high }),
            conditions: method.conditions.clone(),
            cites: vec![
                "Verin.Rules.limitOscillation",
                "Verin.Rules.limitOscillationBounds",
            ],
        });
    }
    Err(Stop::Undecided)
}

/// Whether `u` is built from the variable and constants by sums, products,
/// powers, `exp`, `log`, and `sqrt` only: an exp-log function, continuous
/// on a tail wherever it is real and unbounded (Hardy's field). Divergence
/// alone does not make `sin(u)` oscillate: `sin(2π·floor(x))` is `0` on
/// every integer step (`Verin.Rules.limitOscillation` needs continuity).
fn exp_log(ctx: &Ctx<'_>, u: Expr) -> Result<bool, Error> {
    let mut stack = vec![u];
    while let Some(node) = stack.pop() {
        match ctx.view(node)? {
            NodeView::Integer(_) | NodeView::Rational(_) | NodeView::Symbol(_) => {}
            NodeView::Call {
                function,
                arguments,
            } => {
                let allowed = [
                    BuiltinFunction::Add,
                    BuiltinFunction::Multiply,
                    BuiltinFunction::Power,
                    BuiltinFunction::Exp,
                    BuiltinFunction::Log,
                    BuiltinFunction::Sqrt,
                ];
                // A call without arguments is a constant (π, ℯ).
                if !arguments.is_empty() && !allowed.iter().any(|b| function == b.id()) {
                    return Ok(false);
                }
                stack.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, .. } => stack.push(value),
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// Powers with `y` in the exponent, or with a base mentioning `y` and an
/// exponent that is not a rational number, as `exp(w·log b)`: the form
/// Gruntz's algorithm compares.
fn exponentials(ctx: &Ctx<'_>, f: Expr, y: Expr) -> Result<Expr, Stop> {
    let mut dependence = Dependence::new(ctx, vec![y])?;
    let mut memo = IdMap::default();
    rewrite_powers(ctx, f, &mut dependence, &mut memo)
}

fn rewrite_powers(
    ctx: &Ctx<'_>,
    e: Expr,
    dependence: &mut Dependence,
    memo: &mut IdMap<Expr, Expr>,
) -> Result<Expr, Stop> {
    if !dependence.mentions(ctx, e, 0)? {
        return Ok(e);
    }
    if let Some(&known) = memo.get(&e) {
        return Ok(known);
    }
    let result = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } => {
            let arguments = arguments.to_vec();
            let mut rebuilt = Vec::with_capacity(arguments.len());
            for argument in &arguments {
                rebuilt.push(rewrite_powers(ctx, *argument, dependence, memo)?);
            }
            if function == BuiltinFunction::Power.id() {
                let rational_exponent = matches!(
                    ctx.view(rebuilt[1])?,
                    NodeView::Integer(_) | NodeView::Rational(_)
                );
                if !rational_exponent {
                    let log = ctx.construct_builtin(BuiltinFunction::Log, &[rebuilt[0]])?;
                    let product = ctx.multiply(rebuilt[1], log)?;
                    ctx.construct_builtin(BuiltinFunction::Exp, &[product])?
                } else if rebuilt == arguments {
                    e
                } else {
                    ctx.power(rebuilt[0], rebuilt[1])?
                }
            } else if rebuilt == arguments {
                e
            } else {
                ctx.construct(function, &rebuilt)?
            }
        }
        NodeView::Guarded { .. } => return Err(Stop::Undecided),
        _ => e,
    };
    memo.insert(e, result);
    Ok(result)
}
