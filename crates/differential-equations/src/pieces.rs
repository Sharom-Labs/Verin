//! Candidates cut into cases: along the piecewise values that integrals
//! with parameters have, and with equations between parameters put in.

use verin_kernel::{BuiltinFunction as F, Error, Expr, NodeView};

use crate::build;
use crate::problem::{Equation, Family, Kind, Method, Relation, Solver};

/// The most pieces of one family.
const PIECES: usize = 12;

/// Each family once for every branch of the piecewise values in it whose
/// conditions depend on neither `x` nor `y`. Cases that contradict
/// themselves are left out.
pub(crate) fn split(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    families: Vec<Family>,
) -> Result<Vec<Family>, Error> {
    let mut done = Vec::new();
    for mut family in families {
        // Conjunctions part by part.
        let mut conditions = Vec::new();
        for condition in &family.conditions {
            build::add_condition(solver.ctx, &mut conditions, *condition)?;
        }
        family.conditions = conditions;
        let mut open = vec![family.clone()];
        let mut pieces = Vec::new();
        let mut is_covered = true;
        while let Some(part) = open.pop() {
            solver.ctx.check()?;
            let part = match settled(solver, equation, part)? {
                Settled::Family(part) => *part,
                Settled::Contradiction => continue,
                Settled::Undefined => {
                    is_covered = false;
                    continue;
                }
            };
            let mut next = alternatives(solver, equation, &part)?;
            if next.is_empty() {
                next = branches(solver, equation, &part)?;
            }
            if next.is_empty() {
                pieces.push(part);
                continue;
            }
            if pieces.len() + open.len() + next.len() > PIECES {
                pieces = vec![family];
                break;
            }
            // The first branch is taken next.
            open.extend(next.into_iter().rev());
        }
        if !is_covered {
            // The formula has no value in one of the cases, so that the
            // conditions of the others say what is missing.
            for piece in &mut pieces {
                piece.case.clear();
            }
        }
        done.append(&mut pieces);
    }
    Ok(done)
}

/// What an expression is for some values of its parameters.
pub(crate) struct Case {
    pub(crate) value: Expr,
    pub(crate) conditions: Vec<Expr>,
    /// See [`Family::case`].
    case: Vec<Expr>,
}

impl Case {
    /// The family found with this value.
    pub(crate) fn family(&self, family: Family) -> Family {
        let mut family = family.with_conditions(&self.conditions);
        family.case.extend_from_slice(&self.case);
        family
    }
}

/// The cases of an expression `e` by the parameters in the conditions of
/// its piecewise values: in each, what `e` is there.
pub(crate) fn cases(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    e: Expr,
) -> Result<Vec<Case>, Error> {
    let family = Family::explicit(e, &[], Kind::Particular, Method::Separable);
    let mut found = Vec::new();
    for piece in split(solver, equation, vec![family])? {
        if let Relation::Explicit(e) = piece.relation {
            found.push(Case {
                value: e,
                conditions: piece.conditions,
                case: piece.case,
            });
        }
    }
    Ok(found)
}

/// `family` once for each way one of its conditions between parameters can
/// hold, where that is a disjunction or `u v = 0`; nothing when there is no
/// such condition.
fn alternatives(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    family: &Family,
) -> Result<Vec<Family>, Error> {
    let ctx = solver.ctx;
    let zero = build::integer(ctx, 0)?;
    for (index, &condition) in family.conditions.iter().enumerate() {
        if moves(solver, equation, family, condition)? {
            continue;
        }
        let parts = if let Some(parts) = build::arguments_of(ctx, condition, F::Or)? {
            parts.to_vec()
        } else if let Some(&[a, b]) = build::arguments_of(ctx, condition, F::Equal)? {
            let gap = build::rewritten(ctx, "factor", build::subtract(ctx, a, b)?)?;
            let gap = build::unguard(ctx, gap, &mut Vec::new())?;
            let mut factors = Vec::new();
            build::split_product(ctx, gap, &mut factors)?;
            factors.retain(|factor| {
                !matches!(
                    ctx.view(*factor),
                    Ok(NodeView::Integer(_) | NodeView::Rational(_))
                )
            });
            if factors.len() < 2 {
                continue;
            }
            let mut parts = Vec::new();
            for factor in factors {
                parts.push(build::equal(ctx, factor, zero)?);
            }
            parts
        } else {
            continue;
        };
        return Ok(parts
            .into_iter()
            .map(|part| {
                let mut family = family.clone();
                replace_condition(&mut family, index, part);
                family
            })
            .collect());
    }
    Ok(Vec::new())
}

/// `family` in each branch of one piecewise value in its relation, or
/// nothing when there is none to split.
fn branches(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    family: &Family,
) -> Result<Vec<Family>, Error> {
    let ctx = solver.ctx;
    let formulas = formulas(family.relation);
    let mut found = None;
    for &formula in &formulas {
        for piece in build::piecewise_parts(ctx, formula)? {
            let mut is_fixed = true;
            for &[_, condition] in branches_of(solver, piece)? {
                is_fixed = is_fixed && !moves(solver, equation, family, condition)?;
            }
            if is_fixed {
                found = Some(piece);
                break;
            }
        }
    }
    let Some(piece) = found else {
        return Ok(Vec::new());
    };
    let (mut result, mut before) = (Vec::new(), Vec::new());
    for &[value, condition] in branches_of(solver, piece)? {
        let mut case = before.clone();
        case.push(condition);
        before.push(build::negation(ctx, condition)?);
        let mut replaced = Vec::new();
        for &formula in &formulas {
            let Some(formula) = build::replace_part(ctx, formula, piece, value)? else {
                return Ok(Vec::new());
            };
            replaced.push(formula);
        }
        let mut conditions = Vec::new();
        for condition in case {
            build::add_condition(ctx, &mut conditions, condition)?;
        }
        let mut part = family.clone().in_case(&conditions);
        part.relation = with_formulas(family.relation, &replaced);
        result.push(part);
    }
    Ok(result)
}

fn branches_of<'w>(solver: &Solver<'_, 'w>, piece: Expr) -> Result<&'w [[Expr; 2]], Error> {
    let arguments = build::arguments_of(solver.ctx, piece, F::Piecewise)?;
    Ok(arguments.unwrap_or(&[]).as_chunks::<2>().0)
}

pub(crate) fn formulas(relation: Relation) -> Vec<Expr> {
    match relation {
        Relation::Explicit(e) | Relation::Implicit(e) => vec![e],
        Relation::Parametric { x, y, .. } => vec![x, y],
    }
}

fn with_formulas(relation: Relation, formulas: &[Expr]) -> Relation {
    match (relation, formulas) {
        (Relation::Explicit(_), &[e]) => Relation::Explicit(e),
        (Relation::Implicit(_), &[e]) => Relation::Implicit(e),
        (Relation::Parametric { parameter, .. }, &[x, y]) => {
            Relation::Parametric { parameter, x, y }
        }
        _ => relation,
    }
}

/// Whether `e` depends on `x`, `y` with its derivatives, or the parameter
/// of a curve.
pub(crate) fn moves(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    family: &Family,
    e: Expr,
) -> Result<bool, Error> {
    let mut moving = vec![equation.x];
    moving.extend(&equation.jets);
    if let Relation::Parametric { parameter, .. } = family.relation {
        moving.push(parameter);
    }
    for symbol in moving {
        if build::mentions(solver.ctx, e, symbol)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The symbol and its value in a condition `symbol = value`.
pub(crate) fn assignment(
    solver: &Solver<'_, '_>,
    condition: Expr,
) -> Result<Option<(Expr, Expr)>, Error> {
    let ctx = solver.ctx;
    let Some(&[a, b]) = build::arguments_of(ctx, condition, F::Equal)? else {
        return Ok(None);
    };
    for (symbol, value) in [(a, b), (b, a)] {
        if matches!(ctx.view(symbol)?, NodeView::Symbol(_)) && !build::mentions(ctx, value, symbol)?
        {
            return Ok(Some((symbol, value)));
        }
    }
    Ok(None)
}

enum Settled {
    Family(Box<Family>),
    /// Its conditions contradict each other.
    Contradiction,
    /// A formula or a condition has no value there.
    Undefined,
}

/// `family` with equations between parameters and constants solved and put
/// into its formulas.
/// A constant with a value is no longer one of the family's constants.
fn settled(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    mut family: Family,
) -> Result<Settled, Error> {
    let ctx = solver.ctx;
    for index in 0..family.conditions.len() {
        // `a² ≤ 0` is `a = 0`, and so are `a ≤ 0` and `a ≥ 0` together.
        let condition = family.conditions[index];
        if let Some(&[a, b]) = build::arguments_of(ctx, condition, F::LessOrEqual)? {
            let reverse = ctx.construct_builtin(F::GreaterOrEqual, &[a, b])?;
            if family.conditions.contains(&reverse) || build::decide(ctx, reverse)?.proved() {
                replace_condition(&mut family, index, build::equal(ctx, a, b)?);
            }
        }
        let condition = family.conditions[index];
        if build::arguments_of(ctx, condition, F::Equal)?.is_none()
            || moves(solver, equation, &family, condition)?
        {
            continue;
        }
        let (symbol, value) = match solved(solver, condition)? {
            Solved::Value(symbol, value) => (symbol, value),
            Solved::Never => return Ok(Settled::Contradiction),
            Solved::Open => continue,
        };
        let at = [(symbol, value)];
        let mut replaced = Vec::new();
        for formula in formulas(family.relation) {
            match build::substitute(ctx, formula, &at)? {
                Some(formula) => replaced.push(formula),
                None => return Ok(Settled::Undefined),
            }
        }
        family.relation = with_formulas(family.relation, &replaced);
        for other in 0..family.conditions.len() {
            if other != index {
                match build::substitute(ctx, family.conditions[other], &at)? {
                    Some(condition) => replace_condition(&mut family, other, condition),
                    None => return Ok(Settled::Undefined),
                }
            }
        }
        if family.constants.contains(&symbol) {
            family.constants.retain(|constant| *constant != symbol);
            if family.kind == Kind::General {
                family.kind = Kind::Particular;
            }
            replace_condition(&mut family, index, build::truth(ctx, true)?);
        } else {
            replace_condition(&mut family, index, build::equal(ctx, symbol, value)?);
        }
    }
    for &condition in &family.conditions {
        if build::decide(ctx, condition)?.refuted()
            || build::decide(ctx, build::bound_on_factors(ctx, condition)?)?.refuted()
            || family
                .conditions
                .contains(&build::negation(ctx, condition)?)
        {
            return Ok(Settled::Contradiction);
        }
    }
    Ok(Settled::Family(Box::new(family)))
}

/// Puts another condition in place of one, in the case of the family too.
fn replace_condition(family: &mut Family, index: usize, condition: Expr) {
    let before = std::mem::replace(&mut family.conditions[index], condition);
    for known in &mut family.case {
        if *known == before {
            *known = condition;
        }
    }
}

enum Solved {
    /// It says that the symbol has this value.
    Value(Expr, Expr),
    /// It holds for no values.
    Never,
    Open,
}

/// An equation between parameters, solved for one of them.
fn solved(solver: &Solver<'_, '_>, condition: Expr) -> Result<Solved, Error> {
    let ctx = solver.ctx;
    if let Some((symbol, value)) = assignment(solver, condition)? {
        return Ok(Solved::Value(symbol, value));
    }
    let Some(&[a, b]) = build::arguments_of(ctx, condition, F::Equal)? else {
        return Ok(Solved::Open);
    };
    let gap = build::subtract(ctx, a, b)?;
    for symbol in verin_rewriting::free_symbols(ctx, gap)? {
        let roots = solver.services.solve(ctx, gap, symbol)?;
        if !roots.complete {
            continue;
        }
        match roots.values.as_slice() {
            [] => return Ok(Solved::Never),
            [root] if build::arguments_of(ctx, root.condition, F::True)?.is_some() => {
                return Ok(Solved::Value(symbol, root.value));
            }
            _ => {}
        }
    }
    Ok(Solved::Open)
}
