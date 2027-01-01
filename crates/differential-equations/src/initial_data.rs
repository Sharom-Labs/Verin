//! Initial and boundary values, imposed on the families of an answer.
//!
//! The step says how many solutions have the data, as far as this is
//! proved: none or exactly one needs to know that no solution is missing
//! from the answer, or the theorem of Picard and Lindelöf. Each solution it
//! returns is checked again, in the equation and at every point.

use verin_kernel::{Error, Expr, FactBits, Truth};

use crate::build;
use crate::check::{self, Verdict};
use crate::problem::{Answer, Completeness, Equation, Family, Kind, Relation, Solver};

/// `y⁽ᵒʳᵈᵉʳ⁾(at) = value`.
#[derive(Clone, Copy, Debug)]
pub struct PointValue {
    pub order: usize,
    pub at: Expr,
    pub value: Expr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Count {
    /// No solution has the data.
    None,
    /// Exactly one, near the points.
    One,
    /// A family with constants left, or several different ones.
    Many,
    /// The returned ones do, and others may.
    AtLeast,
    /// Nothing was found, and nothing was proved.
    NotDecided,
}

#[derive(Clone, Debug)]
pub struct DataAnswer {
    pub families: Vec<Family>,
    pub count: Count,
    /// What kept a family from being used.
    pub open: Vec<&'static str>,
}

/// Values of the constants.
#[derive(Clone, Debug)]
struct Choice {
    values: Vec<(Expr, Expr)>,
    conditions: Vec<Expr>,
}

enum Imposed {
    /// Every way to meet the data; `complete` if there are no others.
    Choices {
        choices: Vec<Choice>,
        complete: bool,
    },
    Open(&'static str),
}

/// The most unknowns eliminated one after the other.
const STEPS: usize = 12;

pub fn impose(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    answer: &Answer,
    data: &[PointValue],
) -> Result<DataAnswer, Error> {
    let ctx = solver.ctx;
    let mut families: Vec<Family> = Vec::new();
    let mut open = Vec::new();
    let mut all_found = matches!(
        &answer.completeness,
        Completeness::Complete { nonzero } if constant_nonzero(solver, nonzero)?
    );
    for family in &answer.families {
        ctx.check()?;
        let imposed = match on_family(solver, equation, family, data) {
            Ok(imposed) => imposed,
            Err(error) if crate::is_undefined(&error) => {
                Imposed::Open("the formula is undefined at a point")
            }
            Err(error) if crate::is_recoverable(&error) => {
                Imposed::Open("the equations for the constants were not read")
            }
            Err(error) => return Err(error),
        };
        let (choices, complete) = match imposed {
            Imposed::Choices { choices, complete } => (choices, complete),
            Imposed::Open(reason) => {
                all_found = false;
                open.push(reason);
                continue;
            }
        };
        all_found &= complete;
        for choice in choices {
            match chosen(solver, equation, family, data, &choice)? {
                Some(Ok(solution)) => {
                    if !is_known(solver, &families, &solution)? {
                        families.push(solution);
                    }
                }
                Some(Err(reason)) => {
                    all_found = false;
                    open.push(reason);
                }
                None => {}
            }
        }
    }
    let count = match families.as_slice() {
        [] if all_found => Count::None,
        [] => Count::NotDecided,
        // Conditions could fail for the values of the parameters.
        [only] if only.constants.is_empty() => {
            if all_found || is_regular(solver, equation, data)? {
                Count::One
            } else {
                Count::AtLeast
            }
        }
        _ => Count::Many,
    };
    Ok(DataAnswer {
        families,
        count,
        open,
    })
}

/// Whether the exceptions of a completeness claim cannot occur.
fn constant_nonzero(solver: &Solver<'_, '_>, nonzero: &[Expr]) -> Result<bool, Error> {
    for e in nonzero {
        let claim = build::nonzero(solver.ctx, *e)?;
        if build::decide(solver.ctx, claim)? != Truth::True {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The values `y(a), y'(a), …` as equations for the constants.
fn on_family(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    family: &Family,
    data: &[PointValue],
) -> Result<Imposed, Error> {
    let ctx = solver.ctx;
    let mut equations = Vec::new();
    match family.relation {
        Relation::Explicit(value) => {
            if !verin_rewriting::is_complete(ctx, value)? {
                return Ok(Imposed::Open("an integral has no value at a point"));
            }
            for point in data {
                let Some(at) = value_at(solver, equation.x, value, point)? else {
                    return Ok(Imposed::Open("the formula is undefined at a point"));
                };
                equations.push(build::subtract(ctx, at, point.value)?);
            }
        }
        Relation::Implicit(e) => {
            if !verin_rewriting::is_complete(ctx, e)? {
                return Ok(Imposed::Open("an integral has no value at a point"));
            }
            for point in data {
                if point.order > 0 {
                    return Ok(Imposed::Open(
                        "the slope of an implicit solution is not imposed",
                    ));
                }
                let at = [(equation.x, point.at), (equation.y(), point.value)];
                let Some(at) = build::substitute(ctx, e, &at)? else {
                    return Ok(Imposed::Open("the formula is undefined at a point"));
                };
                equations.push(at);
            }
        }
        Relation::Parametric { .. } => {
            return Ok(Imposed::Open("a parametric solution is not imposed"));
        }
    }
    let mut found = Vec::new();
    let complete = eliminate(
        solver,
        &family.constants,
        equations,
        Choice {
            values: Vec::new(),
            conditions: Vec::new(),
        },
        STEPS,
        &mut found,
    )?;
    Ok(Imposed::Choices {
        choices: found,
        complete,
    })
}

fn value_at(
    solver: &Solver<'_, '_>,
    x: Expr,
    value: Expr,
    point: &PointValue,
) -> Result<Option<Expr>, Error> {
    let ctx = solver.ctx;
    let mut guards = Vec::new();
    let mut value = build::unguard(ctx, value, &mut guards)?;
    for _ in 0..point.order {
        value = build::unguard(ctx, build::derivative(ctx, value, x)?, &mut guards)?;
    }
    build::substitute(ctx, value, &[(x, point.at)])
}

/// Solves the equations for the constants one at a time. Returns whether
/// every solution was found.
fn eliminate(
    solver: &Solver<'_, '_>,
    unknowns: &[Expr],
    mut equations: Vec<Expr>,
    mut choice: Choice,
    steps: usize,
    found: &mut Vec<Choice>,
) -> Result<bool, Error> {
    let ctx = solver.ctx;
    // Equations without unknowns hold, fail, or are conditions.
    let mut left = Vec::new();
    for e in equations.drain(..) {
        let e = build::unguard(ctx, e, &mut choice.conditions)?;
        let mut open = false;
        for &unknown in unknowns {
            open = open || build::mentions(ctx, e, unknown)?;
        }
        if open {
            left.push(e);
            continue;
        }
        if solver.is_zero(e)? {
            continue;
        }
        if solver.services.is_zero(ctx, e)? == Truth::False
            && verin_rewriting::free_symbols(ctx, e)?.is_empty()
        {
            return Ok(true);
        }
        let holds = build::equal(ctx, e, build::integer(ctx, 0)?)?;
        build::add_condition(ctx, &mut choice.conditions, holds)?;
    }
    if left.is_empty() {
        found.push(choice);
        return Ok(true);
    }
    if steps == 0 {
        return Ok(false);
    }
    // The equation and unknown with the fewest others first.
    let mut best: Option<(usize, usize, Expr)> = None;
    for (index, e) in left.iter().enumerate() {
        let mut inside = Vec::new();
        for &unknown in unknowns {
            if build::mentions(ctx, *e, unknown)? {
                inside.push(unknown);
            }
        }
        if let Some(first) = inside.first()
            && best.is_none_or(|(count, _, _)| inside.len() < count)
        {
            best = Some((inside.len(), index, *first));
        }
    }
    let Some((_, index, unknown)) = best else {
        return Err(crate::internal("an equation lost its unknown"));
    };
    let chosen = left.remove(index);
    let roots = solver.services.solve(ctx, chosen, unknown)?;
    let mut complete = roots.complete;
    for root in &roots.values {
        let replacement = [(unknown, root.value)];
        let mut next = choice.clone();
        build::add_condition(ctx, &mut next.conditions, root.condition)?;
        let mut defined = true;
        for (_, value) in &mut next.values {
            match build::substitute(ctx, *value, &replacement)? {
                Some(new) => *value = new,
                None => defined = false,
            }
        }
        next.values.push((unknown, root.value));
        let mut rest = Vec::with_capacity(left.len());
        for e in &left {
            match build::substitute(ctx, *e, &replacement)? {
                Some(e) => rest.push(e),
                None => defined = false,
            }
        }
        if defined {
            complete &= eliminate(solver, unknowns, rest, next, steps - 1, found)?;
        } else {
            complete = false;
        }
    }
    Ok(complete)
}

/// The family with its constants chosen: `None` if it does not have the
/// data after all, `Some(Err(_))` if this was not decided.
fn chosen(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    family: &Family,
    data: &[PointValue],
    choice: &Choice,
) -> Result<Option<Result<Family, &'static str>>, Error> {
    let ctx = solver.ctx;
    let put = |e: Expr| build::substitute(ctx, e, &choice.values);
    let relation = match family.relation {
        Relation::Explicit(value) => match put(value)? {
            Some(value) => {
                let mut guards = Vec::new();
                let value = solver.services.simplify(ctx, value)?;
                Relation::Explicit(build::unguard(ctx, value, &mut guards)?)
            }
            None => return Ok(None),
        },
        Relation::Implicit(e) => match put(e)? {
            Some(e) => Relation::Implicit(e),
            None => return Ok(None),
        },
        Relation::Parametric { .. } => return Ok(None),
    };
    let free: Vec<Expr> = family
        .constants
        .iter()
        .copied()
        .filter(|c| !choice.values.iter().any(|(key, _)| key == c))
        .collect();
    let kind = if free.len() == family.constants.len() {
        family.kind
    } else {
        Kind::Particular
    };
    let mut conditions = choice.conditions.clone();
    for condition in &family.conditions {
        match put(*condition)? {
            Some(condition) => build::add_condition(ctx, &mut conditions, condition)?,
            None => return Ok(None),
        }
    }
    let mut solution =
        Family::new(relation, &free, kind, family.method).with_conditions(&conditions);
    match check::verify(solver, equation, &solution)? {
        Verdict::Holds(certificate) => {
            solution.conditions.clone_from(&certificate.conditions);
            solution.certificate = Some(certificate);
        }
        Verdict::Fails => return Ok(None),
        Verdict::NotProved => return Ok(Some(Err("a solution with the data was not proved"))),
    }
    // The point itself must be where the formula is a solution, or on the
    // edge of it. A condition that fails on both sides excludes it.
    for point in data {
        let at = [(equation.x, point.at), (equation.y(), point.value)];
        let conditions = solution.conditions.clone();
        for condition in conditions {
            let Some(there) = build::substitute(ctx, condition, &at)? else {
                continue;
            };
            let mut guards = Vec::new();
            let there = build::unguard(ctx, there, &mut guards)?;
            match build::decide(ctx, there)? {
                Truth::True => {}
                Truth::False => return Ok(None),
                _ => build::add_condition(ctx, &mut solution.conditions, there)?,
            }
        }
        if let Relation::Explicit(value) = solution.relation {
            let Some(value) = value_at(solver, equation.x, value, point)? else {
                return Ok(Some(Err("the formula is undefined at a point")));
            };
            let gap = build::subtract(ctx, value, point.value)?;
            if !solver.is_zero(gap)? {
                let holds = build::equal(ctx, gap, build::integer(ctx, 0)?)?;
                if build::decide(ctx, holds)? == Truth::False {
                    return Ok(None);
                }
                if !solution.conditions.contains(&holds) {
                    return Ok(Some(Err("the value at a point was not proved")));
                }
            }
        }
    }
    Ok(Some(Ok(solution)))
}

/// Whether an equal solution was returned already.
fn is_known(
    solver: &Solver<'_, '_>,
    families: &[Family],
    solution: &Family,
) -> Result<bool, Error> {
    for family in families {
        if family.relation == solution.relation {
            return Ok(true);
        }
        if let (Relation::Explicit(a), Relation::Explicit(b)) = (family.relation, solution.relation)
            && solver.is_zero(build::subtract(solver.ctx, a, b)?)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether the data are `y, …, y⁽ⁿ⁻¹⁾` at one point where the theorem of
/// Picard and Lindelöf gives exactly one solution: the equation determines
/// `y⁽ⁿ⁾` there, with derivatives that exist near the point.
fn is_regular(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    data: &[PointValue],
) -> Result<bool, Error> {
    let ctx = solver.ctx;
    let order = equation.order();
    let Some(first) = data.first() else {
        return Ok(false);
    };
    if data.len() != order || data.iter().any(|point| point.at != first.at) {
        return Ok(false);
    }
    let mut at = vec![(equation.x, first.at)];
    for index in 0..order {
        let Some(point) = data.iter().find(|point| point.order == index) else {
            return Ok(false);
        };
        at.push((equation.jets[index], point.value));
    }
    // Linear in the highest derivative, so that it has one value.
    let lead = build::derivative(ctx, equation.left, equation.highest())?;
    if build::mentions(ctx, lead, equation.highest())? {
        return Ok(false);
    }
    let Some(lead) = build::substitute(ctx, lead, &at)? else {
        return Ok(false);
    };
    if build::decide(ctx, build::nonzero(ctx, lead)?)? != Truth::True {
        return Ok(false);
    }
    // Every derivative by a jet, and the equation, is defined on a
    // neighborhood: nothing in them can be undefined anywhere.
    let mut parts = vec![equation.left];
    for &jet in &equation.jets {
        parts.push(build::derivative(ctx, equation.left, jet)?);
    }
    for part in parts {
        if ctx.facts(part)?.bits.contains(FactBits::HAS_PARTIAL) {
            return Ok(false);
        }
    }
    Ok(equation.conditions.is_empty())
}
