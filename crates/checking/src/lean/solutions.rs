//! The solution_set witness is the substitution claim, not a promise
//! that the solver found every solution. Keep the original equation in a
//! lambda: beta reduction, not Cedar's simplifying substitution, plugs in
//! the values. Definedness is a conclusion, never a free assumption.
use super::polynomial::{binds, tuple};
use super::statement::{POWERS, conjunction, side};
use super::{Terms, binders, domain_hypotheses, imports, unsupported};
use crate::checkers::solutions::{read_cases, set_elements, union_parts};
use cedar_kernel::{BuiltinFunction, Certificate, Ctx, Error, Expr, NodeView};
use cedar_lean::LeanClaim;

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
            let (l, r) = (side(t, ctx, a)?, side(t, ctx, b)?);
            goals.extend(l.defined);
            goals.extend(r.defined);
            goals.push(format!("{} = {}", l.term, r.term));
        }
        _ => {
            let f = side(t, ctx, e)?;
            goals.extend(f.defined);
            goals.push(format!("{} = 0", f.term));
        }
    }
    Ok(())
}
pub(super) fn claim(ctx: &Ctx<'_>, c: &Certificate) -> Result<LeanClaim, Error> {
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
        arguments: &[_, listed, cases],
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
    for (i, &x) in listed.iter().enumerate() {
        let name = terms.local(x, i)?;
        body.extend(domain_hypotheses(ctx, x, &name, false)?);
        locals.push(name);
    }
    equation(ctx, &mut terms, ctx.force(input)?, &mut body)?;
    let lambda = format!("(fun ({} : ℂ) => {})", locals.join(" "), conjunction(&body));
    for &x in listed {
        terms.release(x);
    }
    let mut goals = vec![];
    let mut conditions = vec![];
    for (condition, set) in read_cases(ctx, cases)? {
        let cond = terms.condition(condition)?;
        for part in union_parts(ctx, set)? {
            let elements =
                set_elements(ctx, part)?.ok_or_else(|| unsupported("an unsolved solution set"))?;
            for e in elements {
                let values = if listed.len() == 1 {
                    std::slice::from_ref(&e)
                } else {
                    tuple(ctx, e)?
                };
                if values.len() != listed.len() {
                    return Err(unsupported("solution tuple arity"));
                }
                let mut goals_here = vec![];
                let mut args = vec![];
                for &v in values {
                    let s = side(&mut terms, ctx, v)?;
                    goals_here.extend(s.defined);
                    args.push(s.term);
                }
                goals_here.push(format!("({lambda} {})", args.join(" ")));
                goals.push(format!("({cond} → {})", conjunction(&goals_here)));
            }
        }
        conditions.push(cond);
    }
    if goals.is_empty() {
        return Err(unsupported("no listed solutions"));
    }
    goals.push(format!("({})", conditions.join(" ∨ ")));
    for (i, a) in conditions.iter().enumerate() {
        for b in &conditions[..i] {
            goals.push(format!("(¬ ({a} ∧ {b}))"));
        }
    }
    let mut stmt = conjunction(&goals);
    for &g in guards {
        stmt = format!("{} → {stmt}", terms.condition(g)?);
    }
    let statement = format!("{}:\n    {stmt}", binders(ctx, &terms)?);
    let proof = format!(
        "  try simp only [{POWERS}]
  all_goals repeat' first | apply And.intro | intro
  all_goals first | rfl | assumption | (norm_num; done) | ring1 | (field_simp; ring1) | (push_cast; field_simp; ring1) | grind
"
    );
    Ok(LeanClaim {
        imports: imports(true, false),
        statement,
        proof,
    })
}
