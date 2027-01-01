//! Replay the real OSR rule instances recorded by Rubi. The trace supplies
//! witnesses only: each link, including the final construction equality,
//! is checked against the independently printed certificate claim.

mod pieces;
mod real;
mod residual;

use std::{collections::HashSet, fmt::Write};

use verin_kernel::{BuiltinFunction as B, Certificate, Ctx, Error, Expr, NodeView};
use verin_lean::LeanClaim;
use verin_osr::{Domain as OSRDomain, Term, data::integration_entries};

use super::{Coverage, statement::conjunction, terms::unsupported};
use real::{Domain, Real};

pub(crate) const IMPORT: &str = "VerinOSR.Replay";

struct Step<'a> {
    citation: &'a str,
    rule: &'a str,
    bindings: Vec<(&'a str, Expr)>,
    integrand: Expr,
    result: Expr,
    residuals: Vec<[Expr; 3]>,
    nonzero: Vec<Expr>,
}

fn tuple<'a>(ctx: &'a Ctx<'_>, e: Expr) -> Result<&'a [Expr], Error> {
    match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Tuple.id() => Ok(arguments),
        _ => Err(unsupported("invalid Rubi replay tuple")),
    }
}

fn unpack(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    let &[value, guards] = tuple(ctx, e)? else {
        return Err(unsupported("invalid guarded value in Rubi replay"));
    };
    ctx.guarded(value, tuple(ctx, guards)?)
}

fn read<'a>(ctx: &Ctx<'_>, certificate: &Certificate, e: Expr) -> Result<Step<'a>, Error> {
    let (index, integrand, result, bindings, residuals, nonzero, fractional) = match *tuple(ctx, e)?
    {
        [i, f, y, bs, rs] => (i, f, y, bs, rs, &[][..], false),
        [i, f, y, bs, rs, nz, ext] => {
            let NodeView::Integer(ext) = ctx.view(ext)? else {
                return Err(unsupported("invalid Rubi extension flag"));
            };
            match ext.to_i64() {
                Some(n @ (0 | 1)) => (i, f, y, bs, rs, tuple(ctx, nz)?, n == 1),
                _ => return Err(unsupported("invalid Rubi extension flag")),
            }
        }
        _ => return Err(unsupported("invalid Rubi replay step")),
    };
    let NodeView::Integer(index) = ctx.view(index)? else {
        return Err(unsupported("invalid Rubi rule index"));
    };
    let Some(entry) = index
        .to_i64()
        .and_then(|n| usize::try_from(n).ok())
        .and_then(|n| integration_entries().get(n))
    else {
        return Err(unsupported("Rubi rule not in the pinned data"));
    };
    let rule = entry.rule();
    // A non-integer exponent cites the rule's proof under the extension
    // `fractional_powers/1` (`CRule.HoldsF`), replayed like a v1 proof.
    let citation = if fractional {
        verin_osr::data::fractional::integration_theorem(&rule.id, OSRDomain::Real)
            .ok_or_else(|| unsupported("no real proof under fractional_powers/1"))?
    } else {
        rule.record(OSRDomain::Real)
            .filter(|r| r.certified)
            .and_then(|r| r.theorem.as_deref())
            .ok_or_else(|| unsupported("the rule has no certified real OSR theorem"))?
    };
    if !certificate.cites.iter().any(|c| c.0 == citation)
        || !citation
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || "_'.".contains(c))
        || !rule
            .id
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || "_.-".contains(c))
    {
        return Err(unsupported(
            "the OSR rule citation does not match the recorded step",
        ));
    }
    let Term::Apply(_, args) = &rule.pattern else {
        return Err(unsupported("invalid OSR pattern"));
    };
    let [Term::Bind(_, bound, _)] = args.as_slice() else {
        return Err(unsupported("invalid OSR binder"));
    };
    let names = rule
        .variables
        .iter()
        .map(String::as_str)
        .filter(|s| !bound.iter().any(|b| b == s));
    let raw_bindings = tuple(ctx, bindings)?;
    let bindings = names
        .zip(raw_bindings)
        .map(|(n, &e)| Ok((n, unpack(ctx, e)?)))
        .collect::<Result<Vec<_>, Error>>()?;
    if bindings.len() != raw_bindings.len()
        || bindings.len() + bound.len() != rule.variables.len()
        || bindings
            .iter()
            .any(|(n, _)| !n.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'))
    {
        return Err(unsupported("invalid OSR environment bindings"));
    }
    let residuals = tuple(ctx, residuals)?
        .iter()
        .map(|&r| {
            let &[f, value, at] = tuple(ctx, r)? else {
                return Err(unsupported("invalid Rubi residual"));
            };
            Ok([unpack(ctx, f)?, unpack(ctx, value)?, unpack(ctx, at)?])
        })
        .collect::<Result<Vec<_>, Error>>()?;
    Ok(Step {
        citation,
        rule: &rule.id,
        bindings,
        integrand: unpack(ctx, integrand)?,
        result: unpack(ctx, result)?,
        residuals,
        nonzero: nonzero
            .iter()
            .map(|&e| unpack(ctx, e))
            .collect::<Result<_, _>>()?,
    })
}

const V: &str = "verin_v";
const T: &str = "verin_t";

fn region(at: &str, predicates: &[String]) -> String {
    format!(
        "Filter.Eventually (fun {V} : ℝ => {}) (nhds {at})",
        conjunction(predicates)
    )
}

fn derivative(f: &str, value: &str, at: &str) -> String {
    format!("HasDerivAt (fun {V} : ℝ => {value}) {f} {at}")
}

fn rendered_derivative(
    terms: &mut Real<'_, '_>,
    f: Expr,
    value: Expr,
    nonzero: &[Expr],
    mut guards: Domain,
) -> Result<(String, String), Error> {
    let f_at = terms.value(f, T, &mut Domain::default())?;
    terms.value(f, V, &mut guards)?;
    let value = terms.value(value, V, &mut guards)?;
    for &u in nonzero {
        let u = terms.value(u, "", &mut guards)?;
        super::statement::push(&mut guards.explicit, format!("{u} ≠ (0 : ℝ)"));
    }
    Ok((derivative(&f_at, &value, T), region(T, &guards.all())))
}

fn env(bindings: &[(&str, String)]) -> String {
    let entries = bindings
        .iter()
        .map(|(name, value)| format!("if verin_key = \"{name}\" then {value} else "))
        .collect::<String>();
    format!("fun verin_key : String => {entries}0")
}

fn transport(out: &mut String, indent: &str, raw: &str) {
    writeln!(out, "{indent}apply Verin.OSRReplay.transport ({raw})\n{indent}· filter_upwards [verin_region] with verin_v verin_guard; verin_osr_identity\n{indent}· verin_osr_identity").unwrap();
}

fn step_proof(
    terms: &mut Real<'_, '_>,
    out: &mut String,
    index: usize,
    steps: &[Step<'_>],
) -> Result<(), Error> {
    let step = &steps[index];
    let mut guards = Domain::default();
    let bindings = step
        .bindings
        .iter()
        .map(|&(name, expr)| Ok((name, terms.value(expr, "", &mut guards)?)))
        .collect::<Result<Vec<_>, Error>>()?;
    let (statement, domain) =
        rendered_derivative(terms, step.integrand, step.result, &step.nonzero, guards)?;
    writeln!(
        out,
        "  have verin_d{index} ({T} : ℝ) (verin_region : {domain}) : {statement} := by\n    have verin_point := Filter.Eventually.self_of_nhds verin_region"
    ).unwrap();
    let mut children = Vec::new();
    for (hole, &[f, value, at]) in step.residuals.iter().enumerate() {
        let primitive = terms.value(value, V, &mut Domain::default())?;
        let name = if let Some(child) = steps
            .iter()
            .enumerate()
            .skip(index + 1)
            .find(|(_, s)| s.integrand == f && s.result == value)
            .map(|(i, _)| i)
        {
            format!("verin_d{child}")
        } else {
            // An algorithm may close a residual. Check its actual derivative.
            let name = format!("verin_residual{hole}");
            let (claim, region) = rendered_derivative(terms, f, value, &[], Domain::default())?;
            writeln!(out, "    have {name} ({T} : ℝ) (verin_region : {region}) : {claim} := by\n      have verin_point := Filter.Eventually.self_of_nhds verin_region").unwrap();
            pieces::prove_residual(terms, out, f, value, &steps[index + 1..], index + 1)?;
            name
        };
        let at = terms.value(at, T, &mut Domain::default())?;
        children.push((
            format!("(fun {V} : ℝ => {primitive})"),
            format!("({name} {at} (by verin_osr_region verin_region))"),
        ));
    }
    let env = env(&bindings);
    let cite = format!("{} \"{}\"", step.citation, step.rule);
    writeln!(out, "    verin_osr_cite {cite} as verin_holds, verin_rule").unwrap();
    writeln!(out, "    let verin_env : String → ℝ := {env}").unwrap();
    writeln!(out, "    have verin_raw := verin_holds verin_env (by verin_osr_reduce {cite} <;> verin_osr_defined) {T} (by\n      filter_upwards [verin_region] with verin_v verin_guard\n      verin_osr_reduce {cite} <;> verin_osr_defined)").unwrap();
    if step.residuals.is_empty() {
        writeln!(
            out,
            "    have verin_deriv := verin_raw.2\n    verin_osr_reduce {cite} at verin_deriv"
        )
        .unwrap();
    } else {
        let mut phi = String::new();
        for (hole, (function, _)) in children.iter().enumerate() {
            write!(
                phi,
                "if verin_key = (verin_rule.integrals[{hole}]!).1 then {function} verin_v else "
            )
            .unwrap();
        }
        writeln!(
            out,
            "    let verin_phi : String → ℝ → ℝ := fun verin_key verin_v => {phi}0"
        )
        .unwrap();
        writeln!(out, "    have verin_deriv := (verin_raw.2 verin_phi (by\n      intro verin_hole verin_mem\n      verin_osr_reduce {cite} at verin_mem\n      rcases verin_mem with {}\n      all_goals verin_osr_reduce {cite}\n      all_goals first {})).2", vec!["rfl"; step.residuals.len()].join(" | "), children.iter().map(|(_, p)| format!("| verin_osr_residual {p} on verin_region")).collect::<Vec<_>>().join(" ")).unwrap();
        writeln!(out, "    verin_osr_reduce {cite} at verin_deriv").unwrap();
    }
    // Congruence checks only need the reduced derivative, not the raw OSR
    // rule and environment. Leave any scaffolding the reduced type uses.
    for name in [
        "verin_raw",
        "verin_phi",
        "verin_env",
        "verin_rule",
        "verin_holds",
    ] {
        if name != "verin_phi" || !step.residuals.is_empty() {
            writeln!(out, "    try clear {name}").unwrap();
        }
    }
    transport(out, "    ", "verin_deriv");
    Ok(())
}

/// Pull out constant factors and add certified summands, just as the Rubi
/// search does. `transport` later checks the equality with the actual answer.
fn compose(terms: &mut Real<'_, '_>, f: Expr, steps: &[Step<'_>]) -> Result<String, Error> {
    if let Some(i) = steps.iter().position(|s| s.integrand == f) {
        return Ok(format!("verin_d{i} {T} (by verin_osr_region verin_region)"));
    }
    if let NodeView::Guarded { value, .. } = terms.ctx.view(f)? {
        return compose(terms, value, steps);
    }
    if let Ok(c) = terms.value(f, "", &mut Domain::default()) {
        return Ok(format!("(hasDerivAt_id {T}).const_mul {c}"));
    }
    if let NodeView::Call {
        function,
        arguments,
    } = terms.ctx.view(f)?
    {
        if function == B::Add.id() {
            let mut ds = arguments.iter().map(|&p| compose(terms, p, steps));
            if let Some(first) = ds.next() {
                return ds.try_fold(first?, |d, e| Ok(format!("({d}).add ({})", e?)));
            }
        }
        if function == B::Multiply.id() {
            let (mut factors, mut rest) = (Vec::new(), Vec::new());
            for &p in arguments {
                match terms.value(p, "", &mut Domain::default()) {
                    Ok(c) => factors.push(c),
                    Err(_) => rest.push(p),
                }
            }
            if !factors.is_empty() {
                let inside = terms.ctx.construct_builtin(B::Multiply, &rest)?;
                let proof = compose(terms, inside, steps)?;
                return Ok(format!("({proof}).const_mul ({})", factors.join(" * ")));
            }
        }
    }
    Err(unsupported(
        "no recorded Rubi composition for the integrand",
    ))
}

pub(super) fn claim(
    ctx: &Ctx<'_>,
    certificate: &Certificate,
) -> Result<(LeanClaim, Coverage), Error> {
    let &[f, x, result, trace] = certificate.payload.as_slice() else {
        return Err(unsupported("no replayable real OSR match was recorded"));
    };
    // The recorder can reuse a subtree for several residuals. Keep the
    // last occurrence of identical instances, so parents still find their
    // descendants when walking the trace backwards.
    let steps = tuple(ctx, trace)?;
    let mut seen = HashSet::new();
    let mut steps = steps
        .iter()
        .rev()
        .filter_map(|&e| seen.insert(e).then_some(e))
        .map(|e| read(ctx, certificate, e))
        .collect::<Result<Vec<_>, _>>()?;
    steps.reverse();
    if steps.len() > 256 {
        return Err(unsupported("Rubi replay trace length"));
    }
    if certificate
        .cites
        .iter()
        .filter(|c| c.0.starts_with("OSR.") || c.0.starts_with("Verin.Rules.Rubi."))
        .any(|c| !steps.iter().any(|s| c.0 == s.citation))
    {
        return Err(unsupported(
            "OSR citations not accounted for in the replay trace",
        ));
    }
    let mut terms = Real::new(ctx, x)?;
    let mut guards = Domain::default();
    let integrand = terms.value(f, T, &mut Domain::default())?;
    terms.value(f, V, &mut guards)?;
    let primitive = terms.value(result, V, &mut guards)?;
    let mut proof = String::from("  classical\n");
    proof.push_str("  have verin_point := Filter.Eventually.self_of_nhds verin_region\n");
    for i in (0..steps.len()).rev() {
        step_proof(&mut terms, &mut proof, i, &steps)?;
    }
    let all = guards.all();
    let mut conclusion = derivative(&integrand, &primitive, T);
    let prove_region = all != guards.explicit;
    if prove_region {
        // State the full neighborhood, not just a pointwise sign: the
        // derivative is of the real interpretation throughout this region.
        conclusion = format!("{} ∧ {conclusion}", region(T, &all));
    }
    pieces::finish(&mut terms, &mut proof, f, result, &steps, prove_region)?;
    let parameters = terms
        .parameters
        .iter()
        .enumerate()
        .map(|(i, &e)| {
            let name = format!("verin_param{i}");
            let mut binder = format!("({name} : ℝ) ");
            if let Some(sign) = terms.sign(e, &name)? {
                write!(binder, "(verin_sign{i} : {sign}) ").unwrap();
            }
            Ok(binder)
        })
        .collect::<Result<String, Error>>()?;
    let make_claim = |guards: &[String]| LeanClaim {
        imports: vec![IMPORT.into()],
        statement: format!(
            "{parameters}({T} : ℝ) (verin_region : {}) : {conclusion}",
            region(T, guards)
        ),
        proof: proof.clone(),
    };
    let whole = make_claim(&guards.explicit);
    // The guards are premises, and so are the denominators and arguments of
    // logarithms that must not be zero. Where both sides have a value these
    // hold. Without a neighborhood like that, nothing was differentiated.
    if !crate::checkers::witness::has_open_witness(ctx, x, &[f, result])? {
        return Ok((
            whole,
            Coverage::Partial(
                "no neighborhood was found in which the integrand and the answer have a value; \
                 the theorem also holds if there is none"
                    .into(),
            ),
        ));
    }
    // A whole proof must derive the real branch conditions; the fallback
    // states them explicitly and never upgrades the original certificate.
    let coverage = if all == guards.explicit {
        Coverage::Whole
    } else {
        let narrow = make_claim(&all);
        let proves = format!("the real branch: {}", narrow.statement);
        Coverage::WithFallback(Box::new(narrow), proves)
    };
    Ok((whole, coverage))
}
