//! The solution_set theorem substitutes every listed solution into the
//! original equations. Keep the original equation in a lambda: beta
//! reduction, not Verin's simplifying substitution, plugs in the values.
//! Definedness is a conclusion, never a free assumption.
//!
//! A solve result claims the complete solution set, so the theorem covers
//! the claim only when it also proves completeness: `∀ x, equation x → x
//! = r₁ ∨ …`, for now for one polynomial equation with rational
//! coefficients in one unknown, with no domain or a standard one, whose
//! listed solutions are rational and split it. Otherwise Lean's acceptance
//! raises no level.
use super::Coverage;
use super::polynomial::{binds, tuple};
use super::statement::{POWERS, conjunction};
use super::{Terms, binders, domain_hypotheses, imports, unsupported};
use crate::checkers::polynomial::reading::Atoms;
use crate::checkers::roots::reading::number;
use crate::checkers::solutions::{
    finite_members, in_unknown_domain, read_cases, set_elements, union_parts,
};
use verin_kernel::{BuiltinFunction, Certificate, Ctx, Error, Expr, NodeView, Rational};
use verin_lean::LeanClaim;
use verin_polynomials::RationalPolynomial as P;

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
    for (i, &x) in listed.iter().enumerate() {
        let name = terms.local(x, i)?;
        if let NodeView::Symbol(id) = ctx.view(x)?
            && let Some(domain) = ctx.symbol_definition(id)?.domain
        {
            states_domains &= terms.domain(domain).is_ok();
        }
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
    let mut goals = vec![];
    let mut conditions = vec![];
    // The statement has the standard set and the sign of an unknown, and
    // no other part of its declared domain, such as an interval.
    let mut inside = true;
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
                for (&x, &v) in listed.iter().zip(values) {
                    inside &= in_unknown_domain(ctx, x, v)?;
                    let s = terms.side(v)?;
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
    let complete = if states_domains && guards.is_empty() && terms.variables.is_empty() {
        completeness(ctx, input, listed, cases, &lambda, body.len())?
    } else {
        None
    };
    let mut proof = String::new();
    let coverage = match complete {
        Some((proposition, tactic)) => {
            stmt = format!("{proposition} ∧\n    {stmt}");
            proof.push_str(&format!("  refine ⟨?_, ?_⟩\n  · {tactic}"));
            // The theorem itself shows that each listed value is a solution,
            // so the unknown's conditions in it hold somewhere.
            if inside {
                Coverage::Whole
            } else {
                Coverage::Partial(
                    "a listed solution is not known to lie in the declared domain".into(),
                )
            }
        }
        None if !states_domains => Coverage::Partial(
            "the Lean statement does not say that the solutions lie in the unknowns' domain".into(),
        ),
        None => Coverage::Partial(
            "the Lean statement does not prove that the solution set is complete".into(),
        ),
    };
    let statement = format!("{}:\n    {stmt}", binders(ctx, &terms)?);
    proof.push_str(&format!(
        "  try simp only [{POWERS}]
  all_goals repeat' first | apply And.intro | intro
  all_goals first | rfl | assumption | (norm_num; done) | ring1 | (field_simp; ring1) | (push_cast; field_simp; ring1) | grind
"
    ));
    Ok((
        LeanClaim {
            imports: imports(true, false),
            statement,
            proof,
        },
        coverage,
    ))
}

fn rational(q: &Rational) -> String {
    if q.is_integer() {
        format!("({} : ℂ)", q.numerator())
    } else {
        format!("(({} : ℂ) / {})", q.numerator(), q.denominator())
    }
}

/// `(∀ x, equation x → x = r₁ ∨ …)` and its proof, for one polynomial
/// equation with rational coefficients in the one unknown (no parameters,
/// guards or conditions), answered by one finite set of distinct rationals
/// `rᵢ` with `p = c ∏ (x − rᵢ)^mᵢ`: dividing by `c` and multiplying by the
/// missing powers gives `(∏ (x − rᵢ))^M = 0`, `M = max mᵢ`. `None` for
/// any other shape.
fn completeness(
    ctx: &Ctx<'_>,
    input: Expr,
    listed: &[Expr],
    cases: Expr,
    lambda: &str,
    conjuncts: usize,
) -> Result<Option<(String, String)>, Error> {
    let &[x] = listed else {
        return Ok(None);
    };
    let cases = read_cases(ctx, cases)?;
    let &[(condition, set)] = cases.as_slice() else {
        return Ok(None);
    };
    if !matches!(ctx.view(condition)?, NodeView::Call { function, .. } if function == BuiltinFunction::True.id())
    {
        return Ok(None);
    }
    let &[part] = union_parts(ctx, set)?.as_slice() else {
        return Ok(None);
    };
    let Some(members) = finite_members(ctx, part)? else {
        return Ok(None);
    };
    let mut roots: Vec<Rational> = Vec::with_capacity(members.len());
    for member in members {
        match number(ctx, member)? {
            Some(r) if !roots.contains(&r) => roots.push(r),
            _ => return Ok(None),
        }
    }
    // The equation as the polynomial `left − right` (or `f`).
    let form = match ctx.view(input)? {
        NodeView::Call {
            function,
            arguments: &[left, right],
        } if function == BuiltinFunction::Equal.id() => {
            let minus = ctx.integer(verin_kernel::Integer::from_i64(-1))?;
            let negated = ctx.construct_builtin(BuiltinFunction::Multiply, &[minus, right])?;
            ctx.construct_builtin(BuiltinFunction::Add, &[left, negated])?
        }
        NodeView::Call { function, .. }
            if function == BuiltinFunction::Equal.id() || function == BuiltinFunction::And.id() =>
        {
            return Ok(None);
        }
        NodeView::Guarded { .. } => return Ok(None),
        _ => input,
    };
    let atoms = Atoms::of(ctx, &[form])?;
    if atoms.list != [x] {
        return Ok(None);
    }
    let Some(polynomial) = atoms.polynomial(ctx, form)? else {
        return Ok(None);
    };
    let mut coefficients = Vec::new();
    for (monomial, q) in polynomial.terms() {
        if !q.imaginary.is_zero() {
            return Ok(None);
        }
        let k = monomial[0] as usize;
        if coefficients.len() <= k {
            coefficients.resize(k + 1, Rational::ZERO);
        }
        coefficients[k] = q.real.clone();
    }
    let mut rest = P::new(coefficients);
    if rest.degree().is_none_or(|d| d == 0) {
        return Ok(None);
    }
    let run = ctx.run();
    let mut multiplicities = Vec::with_capacity(roots.len());
    for r in &roots {
        let linear = P::new(vec![r.negate(), Rational::ONE]);
        let mut m = 0;
        while let Ok(quotient) = rest.divide_exact(&linear, run) {
            rest = quotient;
            m += 1;
        }
        if m == 0 {
            return Ok(None);
        }
        multiplicities.push(m);
    }
    if rest.degree() != Some(0) {
        return Ok(None);
    }
    let scale = rest.leading_coefficient().reciprocal()?;
    let most = *multiplicities.iter().max().unwrap_or(&1);
    let x = "verin_x";
    let linear: Vec<String> = roots
        .iter()
        .map(|r| format!("({x} - {})", rational(r)))
        .collect();
    let mut factor = rational(&scale);
    for (l, &m) in linear.iter().zip(&multiplicities) {
        if m < most {
            factor.push_str(&format!(" * {l} ^ {}", most - m));
        }
    }
    let disjunction = roots
        .iter()
        .map(|r| format!("{x} = {}", rational(r)))
        .collect::<Vec<_>>()
        .join(" ∨ ");
    let proposition = format!("(∀ {x} : ℂ, {lambda} {x} → {disjunction})");
    let projection = ".2".repeat(conjuncts.saturating_sub(1));
    let exponent = if most > 1 {
        format!("(exp := {most}) ")
    } else {
        String::new()
    };
    let tactic = format!(
        "intro {x} verin_holds
    have verin_equation := verin_holds{projection}
    beta_reduce at verin_equation
    try simp only [{POWERS}] at verin_equation
    have verin_product : {} = 0 := by
      linear_combination {exponent}({factor}) * verin_equation
    simp only [mul_eq_zero, sub_eq_zero] at verin_product
    tauto
",
        linear.join(" * ")
    );
    Ok(Some((proposition, tactic)))
}
