//! The solution_set theorem substitutes every listed solution into the
//! original equations. Keep the original equation in a lambda: beta
//! reduction, not Verin's simplifying substitution, plugs in the values.
//! Definedness is a conclusion, never a free assumption.
//!
//! A solve result claims the complete solution set, so a theorem covers the
//! claim only when it also proves completeness: under every case, `∀ x,
//! equation x → x = r₁ ∨ …` (`False` where no value is listed). Verin finds
//! the proof for one equation in one unknown that is algebraic: polynomial
//! in the unknown, letters, radicals, and inverses (see [`identities`]).
//! Otherwise the theorem says only that the listed values are solutions,
//! and Lean's acceptance raises no level.
mod cases;
mod conditions;
mod identities;

use super::Coverage;
use super::polynomial::{binds, tuple};
use super::statement::conjunction;
use super::{Terms, binders, domain_hypotheses, imports, unsupported};
use crate::checkers::points::symbols;
use crate::checkers::solutions::in_unknown_domain;
use crate::checkers::witness::has_witness;
use cases::{Goal, Problem};
use verin_kernel::{BuiltinFunction, Certificate, Ctx, Error, Expr, NodeView};
use verin_lean::{LeanClaim, translation::Domain};

fn equation(
    ctx: &Ctx<'_>,
    t: &mut Terms<'_, '_>,
    e: Expr,
    goals: &mut Vec<String>,
) -> Result<(), Error> {
    match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => {
            for &g in conditions {
                goals.push(t.condition(g)?)
            }
            equation(ctx, t, value, goals)?;
        }
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::And.id() => {
            for &arg in arguments {
                equation(ctx, t, arg, goals)?;
            }
        }
        NodeView::Call {
            function,
            arguments: &[a, b],
        } if function == BuiltinFunction::Equal.id() => {
            let (l, r) = (t.side(a)?, t.side(b)?);
            goals.extend(l.defined);
            goals.extend(r.defined);
            goals.push(format!("{} = {}", l.term, r.term));
        }
        _ => {
            let f = t.side(e)?;
            goals.extend(f.defined);
            goals.push(format!("{} = 0", f.term));
        }
    }
    Ok(())
}
pub(super) fn claim(ctx: &Ctx<'_>, c: &Certificate) -> Result<(LeanClaim, Coverage), Error> {
    binds(ctx, c, &c.payload)?;
    let &[input, vars, result] = c.payload.as_slice() else {
        return Err(unsupported("solution payload"));
    };
    let result = ctx.force(result)?;
    let (result, guards) = match ctx.view(result)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (result, &[][..]),
    };
    let NodeView::Call {
        function,
        arguments: &[header, listed, cases],
    } = ctx.view(result)?
    else {
        return Err(unsupported("solution value"));
    };
    let vars = tuple(ctx, vars)?;
    let listed = tuple(ctx, listed)?;
    if Some(function) != ctx.registry().function("solution")
        || listed.is_empty()
        || (!vars.is_empty() && vars != listed)
    {
        return Err(unsupported("solution variables"));
    }
    let mut terms = Terms::new(ctx);
    let mut body = vec![];
    let mut locals = vec![];
    // The hypotheses say all of a standard set, but only the number set and
    // the sign of another one: `Interval(0, 1)` becomes a nonnegative real.
    let mut states_domains = true;
    let mut reals = true;
    for (i, &x) in listed.iter().enumerate() {
        let name = terms.local(x, i)?;
        let mut real = false;
        if let NodeView::Symbol(id) = ctx.view(x)?
            && let Some(domain) = ctx.symbol_definition(id)?.domain
        {
            let domain = terms.domain(domain);
            states_domains &= domain.is_ok();
            real = matches!(domain, Ok(Domain::Reals));
        }
        reals &= real;
        body.extend(domain_hypotheses(ctx, x, &name, false)?);
        locals.push(name);
    }
    let input = ctx.force(input)?;
    if !crate::checkers::solutions::matching_equations(ctx, input, header)? {
        return Err(unsupported("solution header does not match its equations"));
    }
    equation(ctx, &mut terms, input, &mut body)?;
    let lambda = format!("(fun ({} : ℂ) => {})", locals.join(" "), conjunction(&body));
    for &x in listed {
        terms.release(x);
    }
    let cases = cases::read(ctx, &mut terms, listed, cases)?;
    let problem = Problem {
        unknowns: listed,
        input,
        lambda,
        real: matches!(body.as_slice(), [first, _, ..] if listed.len() == 1
            && *first == "(verin_unknown_0.im = 0)"),
        body,
        guards,
    };
    // The statement has the standard set and the sign of an unknown, and
    // no other part of its declared domain, such as an interval.
    let mut inside = true;
    for element in cases.iter().flat_map(|c| &c.elements) {
        for (&x, &v) in listed.iter().zip(element) {
            // That a value with letters is real is part of the theorem.
            let proved = reals && !symbols(ctx, &[v])?.is_empty();
            inside &= proved || in_unknown_domain(ctx, x, v)?;
        }
    }
    let mut substituted: Vec<Goal> = Vec::new();
    let mut complete: Option<Vec<Goal>> = Some(Vec::new());
    for case in &cases {
        substituted.extend(problem.listed(ctx, &mut terms, case)?);
        let Some(goals) = &mut complete else { continue };
        match problem.complete(ctx, &mut terms, case)? {
            Some((proposition, _)) if proposition.is_empty() => {}
            Some(goal) => goals.push(goal),
            None => complete = None,
        }
    }
    let premise = guards
        .iter()
        .map(|&g| terms.condition(g))
        .collect::<Result<Vec<_>, _>>()?;
    let binders = binders(ctx, &terms)?;
    let claim = |goals: &[Goal]| {
        let (proposition, proof) = cases::assemble(goals);
        let mut statement = format!("{binders}:\n    ");
        let mut introduce = String::new();
        for (i, guard) in premise.iter().enumerate() {
            statement.push_str(&format!("{guard} → "));
            introduce.push_str(&format!("  intro verin_guard{i}\n"));
        }
        if premise.is_empty() {
            statement.push_str(&proposition);
        } else {
            statement.push_str(&format!("({proposition})"));
        }
        let mut imports = imports(true, false);
        imports.push("Mathlib.Tactic.LinearCombination".into());
        if proof.contains("Verin.Replay.") {
            imports.push("Verin.Replay.RealRoots".into());
        }
        LeanClaim {
            imports,
            statement,
            proof: introduce + &proof,
        }
    };
    let part = (!substituted.is_empty()).then(|| claim(&substituted));
    // A theorem about parameters says nothing when no value satisfies the
    // answer's conditions or the declared domains.
    let premise = match guards {
        [] => None,
        guards => Some(ctx.construct_builtin(BuiltinFunction::And, guards)?),
    };
    let occurs = terms.variables.is_empty() && guards.is_empty()
        || has_witness(ctx, premise, [input, input], &[])?;
    let missing = if !states_domains {
        "the Lean statement does not say that the solutions lie in the unknowns' domain"
    } else if !inside {
        "a listed solution is not known to lie in the declared domain"
    } else if !occurs {
        "no values were found that satisfy the answer's conditions and the declared domains"
    } else {
        ""
    };
    if !missing.is_empty() {
        // The listed values may not be solutions, so no part is claimed.
        let claim = part.ok_or_else(|| unsupported("no listed solutions"))?;
        return Ok((claim, Coverage::Partial(missing.into())));
    }
    match (complete, part) {
        (Some(mut goals), part) => {
            goals.extend(substituted);
            goals.extend(conditions::split(ctx, &mut terms, &cases)?);
            let whole = claim(&goals);
            Ok((
                whole,
                match part {
                    Some(part) => Coverage::WithFallback(
                        Box::new(part),
                        format!("{LISTED}: Lean rejected the proof that it is"),
                    ),
                    None => Coverage::Whole,
                },
            ))
        }
        (None, Some(part)) => {
            let why = if cases.iter().any(|c| c.unsolved) {
                "the answer leaves a part of the equations unsolved"
            } else {
                "there is no proof in Lean that the solution set is complete"
            };
            Ok((part, Coverage::Listed(why.into())))
        }
        (None, None) => Err(unsupported(
            "no listed solutions, and no proof that there are none",
        )),
    }
}

/// What the theorem about the listed values proves.
pub(super) const LISTED: &str =
    "that every listed value is a solution, not that the list is complete";
