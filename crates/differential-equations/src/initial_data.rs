//! Initial and boundary values, imposed on the families of an answer.
//!
//! The step says how many solutions have the data, as far as this is
//! proved: none or exactly one needs to know that no solution is missing
//! from the answer, or the theorem of Picard and Lindelöf. Each solution it
//! returns is checked again, in the equation and at every point.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, FactBits, NodeView, Truth};

use crate::build;
use crate::check::{self, Verdict};
use crate::problem::{Answer, Completeness, Equation, Family, Kind, Relation, Solver};
use crate::real_line;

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
    /// A family with constants left, or several that are proved different.
    Many,
    /// The returned ones do, each where its conditions hold, and others
    /// may. Two of them can be the same solution in different forms.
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
                    if is_one_sided(solver, equation, &solution, data)? {
                        all_found = false;
                        open.push("a formula holds on one side of a point only");
                    }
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
    let count = count(solver, equation, data, &families, all_found, &open)?;
    Ok(DataAnswer {
        families,
        count,
        open,
    })
}

fn count(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    data: &[PointValue],
    families: &[Family],
    all_found: bool,
    open: &[&'static str],
) -> Result<Count, Error> {
    if is_regular(solver, equation, data)? || exists_once(solver, equation, data)? {
        // There is exactly one, whatever was found. For y' = y² with
        // y(0) = a it is 0 for a = 0 and another formula otherwise.
        return Ok(if families.is_empty() {
            Count::NotDecided
        } else if open.is_empty() && families.iter().all(|family| family.constants.is_empty()) {
            Count::One
        } else {
            Count::AtLeast
        });
    }
    // Conditions on the parameters alone can fail.
    let mut is_certain = true;
    for family in families {
        for &condition in &family.conditions {
            is_certain = is_certain
                && (build::mentions(solver.ctx, condition, equation.x)?
                    || build::mentions(solver.ctx, condition, equation.y())?);
        }
    }
    Ok(match families {
        [] if all_found => Count::None,
        [] => Count::NotDecided,
        _ if !is_certain => Count::AtLeast,
        [only] if only.constants.is_empty() => {
            if all_found {
                Count::One
            } else {
                Count::AtLeast
            }
        }
        several => {
            if several.iter().any(|family| !family.constants.is_empty())
                || are_different(solver, several)?
            {
                Count::Many
            } else {
                Count::AtLeast
            }
        }
    })
}

/// Whether the theorems of [`real_line`] give exactly one solution. An
/// equation they cannot read proves nothing, and is no error here.
fn exists_once(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    data: &[PointValue],
) -> Result<bool, Error> {
    match real_line::existence(solver, equation, data) {
        Ok(found) => Ok(found.is_unique()),
        Err(error) if crate::is_recoverable(&error) => Ok(false),
        Err(error) => Err(error),
    }
}

/// Whether two of the solutions are proved to be different functions.
fn are_different(solver: &Solver<'_, '_>, families: &[Family]) -> Result<bool, Error> {
    let explicit: Vec<Expr> = families
        .iter()
        // A point where two formulas differ may be outside the conditions.
        .filter(|family| family.conditions.is_empty())
        .filter_map(|family| match family.relation {
            Relation::Explicit(value) => Some(value),
            _ => None,
        })
        .collect();
    for (index, a) in explicit.iter().enumerate() {
        for b in &explicit[index + 1..] {
            let gap = build::subtract(solver.ctx, *a, *b)?;
            if solver.services.is_zero(solver.ctx, gap)? == Truth::False {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// Whether a condition such as `x ≥ 0` has one of the points on its edge:
/// the formula is then a solution on one side only, as `x` is in place of
/// `|x|`.
fn is_one_sided(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    solution: &Family,
    data: &[PointValue],
) -> Result<bool, Error> {
    let ctx = solver.ctx;
    for &condition in &solution.conditions {
        for relation in [F::GreaterOrEqual, F::LessOrEqual] {
            let Some(&[a, b]) = build::arguments_of(ctx, condition, relation)? else {
                continue;
            };
            let gap = build::subtract(ctx, a, b)?;
            if !build::mentions(ctx, gap, equation.x)? && !build::mentions(ctx, gap, equation.y())?
            {
                continue;
            }
            for point in data {
                let at = [(equation.x, point.at), (equation.y(), point.value)];
                let Some(there) = build::substitute(ctx, gap, &at)? else {
                    continue;
                };
                if !build::decide(ctx, build::nonzero(ctx, there)?)?.proved() {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

/// Whether the exceptions of a completeness claim cannot occur.
fn constant_nonzero(solver: &Solver<'_, '_>, nonzero: &[Expr]) -> Result<bool, Error> {
    for e in nonzero {
        let claim = build::nonzero(solver.ctx, *e)?;
        if !build::decide(solver.ctx, claim)?.proved() {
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
    let mut guards = Vec::new();
    match family.relation {
        Relation::Explicit(value) => {
            if !verin_rewriting::is_complete(ctx, value)? {
                return Ok(Imposed::Open("an integral has no value at a point"));
            }
            for point in data {
                let Some(at) = value_at(solver, equation.x, value, point, &mut guards)? else {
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
            conditions: guards,
        },
        STEPS,
        &mut found,
    )?;
    Ok(Imposed::Choices {
        choices: found,
        complete,
    })
}

/// `y⁽ᵒʳᵈᵉʳ⁾` at the point, or `None` where the formula or a rule for its
/// derivative does not hold there, as for `|x|` at zero. What could not be
/// decided about that is added to `conditions`.
fn value_at(
    solver: &Solver<'_, '_>,
    x: Expr,
    value: Expr,
    point: &PointValue,
    conditions: &mut Vec<Expr>,
) -> Result<Option<Expr>, Error> {
    let ctx = solver.ctx;
    let mut guards = Vec::new();
    let mut value = build::unguard(ctx, value, &mut guards)?;
    for _ in 0..point.order {
        value = build::unguard(ctx, build::derivative(ctx, value, x)?, &mut guards)?;
    }
    let at = [(x, point.at)];
    for guard in guards {
        let Some(guard) = build::substitute(ctx, guard, &at)? else {
            return Ok(None);
        };
        let guard = build::unguard(ctx, guard, conditions)?;
        if build::decide(ctx, guard)?.refuted() {
            return Ok(None);
        }
        build::add_condition(ctx, conditions, guard)?;
    }
    build::substitute(ctx, value, &at)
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
///
/// Conditions that fail do not prove that no solution has the data: they
/// say where the formula was shown to be one, and a solution can have a
/// value at a point where its formula has none.
fn chosen(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    family: &Family,
    data: &[PointValue],
    choice: &Choice,
) -> Result<Option<Result<Family, &'static str>>, Error> {
    let ctx = solver.ctx;
    let excluded = Ok(Some(Err("the conditions of a formula fail at a point")));
    let put = |e: Expr| build::substitute(ctx, e, &choice.values);
    let relation = match family.relation {
        Relation::Explicit(value) => match put(value)? {
            Some(value) => {
                let mut guards = Vec::new();
                let value = solver.services.simplify(ctx, value)?;
                Relation::Explicit(build::unguard(ctx, value, &mut guards)?)
            }
            None => return excluded,
        },
        Relation::Implicit(e) => match put(e)? {
            Some(e) => Relation::Implicit(e),
            None => return excluded,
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
    let mut conditions = Vec::new();
    for condition in choice.conditions.iter().chain(&family.conditions) {
        match put(*condition)? {
            Some(condition) => build::add_condition(ctx, &mut conditions, condition)?,
            None => return excluded,
        }
    }
    let mut solution =
        Family::new(relation, &free, kind, family.method).with_conditions(&conditions);
    match check::verify(solver, equation, &solution)? {
        Verdict::Holds(certificate) => {
            solution.conditions.clone_from(&certificate.conditions);
            solution.certificate = Some(certificate);
        }
        Verdict::Fails => return excluded,
        Verdict::NotProved => return Ok(Some(Err("a solution with the data was not proved"))),
    }
    // The point itself must be where the formula is a solution.
    for point in data {
        let at = [(equation.x, point.at), (equation.y(), point.value)];
        let conditions = solution.conditions.clone();
        for condition in conditions {
            let Some(there) = build::substitute(ctx, condition, &at)? else {
                continue;
            };
            let mut guards = Vec::new();
            let there = build::unguard(ctx, there, &mut guards)?;
            if build::decide(ctx, there)?.refuted() {
                return excluded;
            }
            // Dropped only where it is proved.
            build::add_condition(ctx, &mut solution.conditions, there)?;
        }
        if let Relation::Explicit(value) = solution.relation {
            let Some(value) = value_at(solver, equation.x, value, point, &mut solution.conditions)?
            else {
                return Ok(Some(Err("the formula is undefined at a point")));
            };
            let gap = build::subtract(ctx, value, point.value)?;
            if !solver.is_zero(gap)? {
                let holds = build::equal(ctx, gap, build::integer(ctx, 0)?)?;
                // Where the gap has no value, nothing is said about it.
                if build::decide(ctx, holds)?.everywhere() == Truth::False {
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
    for (index, &jet) in equation.jets.iter().enumerate().take(order) {
        let Some(point) = data.iter().find(|point| point.order == index) else {
            return Ok(false);
        };
        at.push((jet, point.value));
    }
    // Linear in the highest derivative, so that it has one value.
    let lead = build::derivative(ctx, equation.left, equation.highest())?;
    if build::mentions(ctx, lead, equation.highest())? {
        return Ok(false);
    }
    let Some(lead) = build::substitute(ctx, lead, &at)? else {
        return Ok(false);
    };
    if !build::decide(ctx, build::nonzero(ctx, lead)?)?.proved() {
        return Ok(false);
    }
    // Every derivative by a jet, and the equation, is defined on a
    // neighborhood: nothing in them can be undefined anywhere.
    let mut parts = vec![equation.left];
    for &jet in &equation.jets {
        parts.push(build::derivative(ctx, equation.left, jet)?);
    }
    if !is_smooth(ctx, equation.left)? {
        return Ok(false);
    }
    for part in parts {
        if ctx.facts(part)?.bits.contains(FactBits::HAS_PARTIAL) {
            return Ok(false);
        }
    }
    Ok(equation.conditions.is_empty())
}

/// Whether `e` is built of functions that have continuous derivatives
/// wherever they are defined, unlike `sign` and a piecewise value.
fn is_smooth(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        ctx.check()?;
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(e)?
        else {
            if matches!(ctx.view(e)?, NodeView::Guarded { .. }) {
                return Ok(false);
            }
            continue;
        };
        let mut is_known = [
            F::Add,
            F::Multiply,
            F::Power,
            F::Exp,
            F::Log,
            F::Sin,
            F::Cos,
            F::Tan,
        ]
        .iter()
        .any(|builtin| function == builtin.id());
        for name in ["sinh", "cosh", "tanh", "arctan"] {
            is_known = is_known || build::is_call(ctx, e, name)?;
        }
        if !is_known {
            return Ok(false);
        }
        stack.extend_from_slice(arguments);
    }
    Ok(true)
}
