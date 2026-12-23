//! Reduce qualified problems to equations and restrictions. Keep the full
//! statement in every residual solve, not just its equality subsystem.
use crate::{
    build, domain,
    equations::Equations,
    function, invalid, polynomial,
    value::{self, Case},
};
use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, Expr, FactBits, NodeView, StandardDomain as D, Truth, Value,
};

pub(crate) fn mapping(v: &Value, key: &str) -> Result<Vec<(Expr, Expr)>, Error> {
    let bad = || invalid(key, format!("pass a mapping for {key}"));
    if matches!(v, Value::Nothing) {
        return Ok(vec![]);
    }
    let Value::List(items) = v else {
        return Err(bad());
    };
    let mut pairs = Vec::new();
    for item in items {
        let Value::List(pair) = item else {
            return Err(bad());
        };
        let [Value::Expr(a), Value::Expr(b)] = pair.as_slice() else {
            return Err(bad());
        };
        if pairs.iter().any(|(x, _)| x == a) {
            return Err(bad());
        }
        pairs.push((*a, *b));
    }
    Ok(pairs)
}

pub(crate) fn member(ctx: &Ctx<'_>, x: Expr, set: Expr) -> Result<Expr, Error> {
    if let Some(items) = value::finite_members(ctx, set)? {
        let tests = items
            .into_iter()
            .map(|v| build::equal(ctx, x, v))
            .collect::<Result<Vec<_>, _>>()?;
        return match tests.as_slice() {
            [] => build::truth(ctx, false),
            [one] => Ok(*one),
            _ => ctx.construct_builtin(F::Or, &tests),
        };
    }
    if build::is_call(ctx, set, "Interval")?
        && let NodeView::Call {
            arguments: [l, r, lo, ro],
            ..
        } = ctx.view(set)?
    {
        let mut tests =
            vec![ctx.construct_builtin(F::Element, &[x, build::call(ctx, "Reals", &[])?])?];
        for (a, b, open) in [(*l, x, *lo), (x, *r, *ro)] {
            tests.push(ctx.construct_builtin(
                if build::is_builtin(ctx, open, F::True)? {
                    F::Less
                } else {
                    F::LessOrEqual
                },
                &[a, b],
            )?);
        }
        return ctx.construct_builtin(F::And, &tests);
    }
    ctx.construct_builtin(F::Element, &[x, set])
}

pub(crate) fn check_domain(ctx: &Ctx<'_>, x: Expr, set: Expr) -> Result<(), Error> {
    let empty = || {
        invalid(
            "domain",
            "the requested and declared domains have empty intersection",
        )
    };
    if let Some(items) = value::finite_members(ctx, set)? {
        for v in items {
            if domain::admits(ctx, v, x)? != Truth::False {
                return Ok(());
            }
        }
        return Err(empty());
    }
    let facts = ctx
        .domain_facts(set)?
        .ok_or_else(|| invalid("domain", "pass a set"))?;
    let a = ctx.facts(x)?.bits;
    let b = facts.bits;
    if [(a, b), (b, a)].iter().any(|(p, q)| {
        p.contains(FactBits::POSITIVE) && q.contains(FactBits::NONPOSITIVE)
            || p.contains(FactBits::NEGATIVE) && q.contains(FactBits::NONNEGATIVE)
    }) {
        return Err(empty());
    }
    let mut bounds = Vec::new();
    let NodeView::Symbol(id) = ctx.view(x)? else {
        return Err(invalid("domain", "expected a symbol"));
    };
    for s in [Some(set), ctx.symbol_definition(id)?.domain]
        .into_iter()
        .flatten()
    {
        if build::is_call(ctx, s, "Interval")?
            && let NodeView::Call {
                arguments: [l, r, lo, ro],
                ..
            } = ctx.view(s)?
        {
            bounds.push((
                *l,
                *r,
                build::is_builtin(ctx, *lo, F::True)?,
                build::is_builtin(ctx, *ro, F::True)?,
            ));
        }
    }
    for &(l, _, lo, _) in &bounds {
        for &(_, r, _, ro) in &bounds {
            if build::decide(
                ctx,
                ctx.construct_builtin(if lo || ro { F::Less } else { F::LessOrEqual }, &[l, r])?,
            )? == Truth::False
            {
                return Err(empty());
            }
        }
    }
    Ok(())
}

/// True means the statement could not be reduced without changing it.
#[allow(clippy::too_many_arguments)]
pub(crate) fn prepare(
    ctx: &Ctx<'_>,
    input: &mut Equations,
    vars: &[Expr],
    domain: &Value,
    given: &Value,
    over: &Value,
    modulus: &Value,
    all: &Value,
) -> Result<bool, Error> {
    let domains = match (domain, vars) {
        (Value::Expr(set), [x]) => vec![(*x, *set)],
        _ => mapping(domain, "domain")?,
    };
    let mut function = false;
    for &v in vars {
        if let domain::Domain::Other(d) = domain::of(ctx, v)?
            && build::is_call(ctx, d, "Functions")?
        {
            function = true;
        }
    }
    if !function && (!matches!(given, Value::Nothing) || !matches!(over, Value::Nothing)) {
        return Err(invalid(
            "unknowns",
            "given and over require a function unknown",
        ));
    }
    let unsupported = function;
    for (x, set) in &domains {
        if !vars.contains(x) || build::mentions(ctx, *set, vars)? {
            return Err(invalid(
                "domain",
                "map unknowns to sets independent of the unknowns",
            ));
        }
        check_domain(ctx, *x, *set)?;
        // Real root isolation and inverse branches must run over the
        // requested domain, not over C followed by a numerical filter.
        if build::is_call(ctx, *set, "Integers")? {
            let declared = domain::of(ctx, *x)?;
            if declared != domain::Domain::Other(*set) {
                let i = vars
                    .iter()
                    .position(|v| v == x)
                    .ok_or_else(|| invalid("domain", "expected an unknown"))?;
                let u = ctx.fresh_symbol(
                    2 + i as u32,
                    verin_kernel::SymbolOptions {
                        domain: Some(*set),
                        ..Default::default()
                    },
                )?;
                input.local.push((*x, u));
                if let domain::Domain::Other(old) = declared {
                    input.constraints.push(member(ctx, *x, old)?);
                }
            }
        } else if domain::of(ctx, *x)? == domain::Domain::Complexes
            && value::finite_members(ctx, *set)?.is_none()
            && ctx
                .domain_facts(*set)?
                .is_some_and(|f| f.domain.standard.contains(D::REALS))
        {
            let i = vars
                .iter()
                .position(|v| v == x)
                .ok_or_else(|| invalid("domain", "expected an unknown"))?;
            let real = build::call(ctx, "Reals", &[])?;
            let u = ctx.fresh_symbol(
                2 + i as u32,
                verin_kernel::SymbolOptions {
                    domain: Some(real),
                    ..Default::default()
                },
            )?;
            input.local.push((*x, u));
            if *set != real {
                input.constraints.push(member(ctx, *x, *set)?);
            }
        } else {
            input.constraints.push(member(ctx, *x, *set)?);
        }
        input
            .equations
            .push(ctx.construct_builtin(F::Element, &[*x, *set])?);
    }
    input.constraints = qualify_order(ctx, &input.constraints, vars, &domains)?;
    if function {
        for (point, v) in mapping(given, "given")? {
            if !build::mentions(ctx, point, vars)? {
                return Err(invalid(
                    "given",
                    "initial data must specify values of the unknown function",
                ));
            }
            input.equations.push(build::equal(ctx, point, v)?);
        }
        for (x, set) in mapping(over, "over")? {
            if !matches!(ctx.view(x)?, NodeView::Symbol(_)) || vars.contains(&x) {
                return Err(invalid("over", "map independent variables to regions"));
            }
            ctx.domain_facts(set)?;
            input
                .equations
                .push(ctx.construct_builtin(F::Element, &[x, set])?);
        }
    }
    if !matches!(modulus, Value::Nothing) {
        let Value::Integer(m) = modulus else {
            return Err(invalid("modulus", "use a positive integer modulus"));
        };
        if m.is_zero() || m.is_negative() {
            return Err(invalid("modulus", "use a positive integer modulus"));
        }
        if function
            || !matches!(all, Value::Nothing)
            || !input.constraints.is_empty()
            || !input.guards.is_empty()
        {
            return Err(invalid(
                "modulus",
                "pass polynomial equations for a congruence",
            ));
        }
        // Modular solving uses a separate path. The residual preserves
        // the original congruences and the canonical residue bounds.
        let m = ctx.integer(m.clone())?;
        let z = build::integer(ctx, 0)?;
        let integers = build::call(ctx, "Integers", &[])?;
        input.equations.clear();
        for &f in &input.forms {
            input
                .equations
                .push(member(ctx, build::divide(ctx, f, m)?, integers)?);
        }
        for &x in vars {
            input.equations.extend([
                member(ctx, x, integers)?,
                ctx.construct_builtin(F::LessOrEqual, &[z, x])?,
                ctx.construct_builtin(F::Less, &[x, m])?,
            ]);
        }
        return Ok(true);
    }
    if !matches!(all, Value::Nothing) {
        let Value::Expr(x) = all else {
            return Err(invalid("for_all", "pass an independent symbol"));
        };
        if !matches!(ctx.view(*x)?, NodeView::Symbol(_)) || vars.contains(x) {
            return Err(invalid(
                "for_all",
                "the identity variable must be a symbol distinct from the unknowns",
            ));
        }
        for eq in &mut input.equations {
            if build::mentions(ctx, *eq, &[*x])? {
                *eq = ctx.construct_builtin(F::ForAll, &[*x, *eq])?;
            }
        }
        if !domain::all_standard(ctx, &[*x])?
            || input
                .constraints
                .iter()
                .any(|&c| build::mentions(ctx, c, &[*x]).unwrap_or(true))
        {
            return Ok(true);
        }
        // Cancellation can turn a denominator into a guard, e.g. x/x.
        // Removing finitely many poles still leaves an infinite identity
        // domain. Never leak the bound symbol into parameter definedness.
        let mut parameters = Vec::new();
        for &guard in &input.guards {
            if !build::mentions(ctx, guard, &[*x])? {
                parameters.push(guard);
                continue;
            }
            let Some(&[l, r]) = build::builtin_arguments(ctx, guard, F::NotEqual)? else {
                return Ok(true);
            };
            let Some(p) = polynomial::read(ctx, build::subtract(ctx, l, r)?, &[*x])? else {
                return Ok(true);
            };
            if p.terms.is_empty() || !p.is_rational(ctx)? {
                return Ok(true);
            }
        }
        input.guards = parameters;
        let mut coeffs = vec![];
        for &form in &input.forms {
            let fraction = polynomial::fraction(ctx, form)?;
            // Decline unless the newly exposed restrictions only remove
            // finitely many values of the bound variable.
            for &guard in &fraction.guards {
                let Some(&[l, r]) = build::builtin_arguments(ctx, guard, F::NotEqual)? else {
                    return Ok(true);
                };
                let Some(p) = polynomial::read(ctx, build::subtract(ctx, l, r)?, &[*x])? else {
                    return Ok(true);
                };
                if p.terms.is_empty() || !p.is_rational(ctx)? {
                    return Ok(true);
                }
            }
            let Some(q) = polynomial::read(ctx, fraction.denominator, &[*x])? else {
                return Ok(true);
            };
            if q.terms.is_empty() || !q.is_rational(ctx)? {
                return Ok(true);
            }
            let Some(p) = polynomial::read(ctx, fraction.numerator, &[*x])? else {
                return Ok(true);
            };
            coeffs.extend(p.terms.into_iter().map(|(_, c)| c));
        }
        input.forms = coeffs;
    }
    // A guard on an unknown restricts the candidates, not the parameters.
    for c in std::mem::take(&mut input.guards) {
        if build::mentions(ctx, c, vars)? {
            input.constraints.push(c);
            input.equations.push(c)
        } else {
            input.guards.push(c)
        }
    }

    Ok(unsupported)
}

/// Order is real-valued, but a compound operand can be real at only some
/// complex candidates. Check those operands without narrowing an unknown.
fn qualify_order(
    ctx: &Ctx<'_>,
    constraints: &[Expr],
    vars: &[Expr],
    domains: &[(Expr, Expr)],
) -> Result<Vec<Expr>, Error> {
    let mut qualified = Vec::with_capacity(constraints.len());
    for &test in constraints {
        if let NodeView::Call {
            function,
            arguments,
        } = ctx.view(test)?
            && [F::Less, F::LessOrEqual, F::Greater, F::GreaterOrEqual]
                .iter()
                .any(|f| function == f.id())
        {
            let &[left, right] = arguments else {
                return Err(invalid("expression", "expected two sides of an inequality"));
            };
            let mut unknown_operands = Vec::new();
            for operand in [left, right] {
                if !ctx.facts(operand)?.domain.standard.contains(D::REALS) {
                    unknown_operands.push(operand);
                }
            }
            if !unknown_operands.is_empty() {
                let mut qualify = false;
                for &x in vars {
                    if !build::mentions(ctx, test, &[x])?
                        || ctx.facts(x)?.domain.standard.contains(D::REALS)
                    {
                        continue;
                    }
                    let mut requested_real = false;
                    for &(v, set) in domains {
                        if v == x
                            && ctx
                                .domain_facts(set)?
                                .is_some_and(|f| f.domain.standard.contains(D::REALS))
                        {
                            requested_real = true;
                            break;
                        }
                    }
                    if requested_real {
                        continue;
                    }
                    if arguments.contains(&x) {
                        return Err(invalid(
                            "domain",
                            "order comparisons need real operands; constrain the unknown to Reals or compare a real-valued expression",
                        ));
                    }
                    qualify = true;
                }
                if qualify {
                    let reals = build::call(ctx, "Reals", &[])?;
                    for operand in unknown_operands {
                        qualified.push(member(ctx, operand, reals)?);
                    }
                }
            }
        }
        qualified.push(test);
    }
    Ok(qualified)
}

pub(crate) fn filter(
    ctx: &Ctx<'_>,
    input: &Equations,
    vars: &[Expr],
    cases: Vec<Case>,
    next: &mut u32,
) -> Result<Vec<Case>, Error> {
    if input.constraints.is_empty() && input.local.is_empty() {
        return Ok(cases);
    }
    let residual = || function::unsolved(ctx, &input.equations, vars);
    let mut out = Vec::new();
    for case in cases {
        let mut branches = vec![(case.condition, Vec::new())];
        let mut incomplete = false;
        for part in value::union_parts(ctx, case.set)? {
            let image = value::image_parts(ctx, part)?;
            let family = image.map(|(args, _)| args);
            let members = if let Some(items) = value::finite_members(ctx, part)? {
                items
            } else if let Some([element, ..]) = family {
                vec![*element]
            } else {
                incomplete = true;
                break;
            };
            for member in members {
                ctx.check()?;
                let vals = value::element_values(ctx, member, vars.len())?;
                let replacements: Vec<_> = vars.iter().copied().zip(vals).collect();
                let mut tests = Vec::new();
                for &test in &input.constraints {
                    let Some(t) = build::substitute(ctx, test, &replacements)? else {
                        tests.push(build::truth(ctx, false)?);
                        break;
                    };
                    tests.push(t);
                }
                let Some(keep) = build::qualification(ctx, &tests)? else {
                    continue;
                };
                if let Some(([_, free @ ..], Some(where_))) = image {
                    if let Some(condition) = build::conjunction(ctx, &[where_, keep])? {
                        let set = value::image_set_where(ctx, member, free, Some(condition))?;
                        for (_, items) in &mut branches {
                            items.push(set);
                        }
                    }
                    continue;
                }
                if let Some([_, free @ ..]) = family
                    && build::mentions(ctx, keep, free)?
                {
                    if let Some(set) = crate::inequalities::restrict(ctx, member, free, keep, next)?
                    {
                        for (_, items) in &mut branches {
                            items.push(set)
                        }
                        continue;
                    }
                    incomplete = true;
                    break;
                }
                let set = if family.is_some() {
                    part
                } else {
                    value::finite_set(ctx, &[member])?
                };
                if build::is_builtin(ctx, keep, F::True)? {
                    for (_, items) in &mut branches {
                        items.push(set)
                    }
                    continue;
                }
                if branches.len() >= 128 {
                    incomplete = true;
                    break;
                }
                let not = ctx.construct_builtin(F::Not, &[keep])?;
                let mut next = vec![];
                for (c, items) in branches {
                    if let Some(yes) = build::conjunction(ctx, &[c, keep])? {
                        let mut new = items.clone();
                        new.push(set);
                        next.push((yes, new))
                    }
                    if let Some(no) = build::conjunction(ctx, &[c, not])? {
                        next.push((no, items))
                    }
                }
                branches = next;
            }
        }
        if incomplete {
            out.push(Case {
                condition: case.condition,
                set: residual()?,
            });
            continue;
        }
        for (condition, parts) in branches {
            out.push(Case {
                condition,
                set: value::union(ctx, &parts)?,
            })
        }
    }
    Ok(out)
}
