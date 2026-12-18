//! Replay the real OSR rule instances recorded by Rubi. The trace supplies
//! witnesses only: each link, including the final construction equality,
//! is checked against the independently printed certificate claim.

mod real;
mod residual;

use std::fmt::Write;

use cedar_kernel::{BuiltinFunction as B, Certificate, Ctx, Error, Expr, NodeView};
use cedar_lean::LeanClaim;
use cedar_osr::{Domain as OSRDomain, Term, data::integration_entries};

use super::{Coverage, statement::conjunction, terms::unsupported};
use real::{Domain, Real};

pub(crate) const IMPORT: &str = "CedarOSR.Replay";

struct Step<'a> {
    citation: &'a str,
    rule: &'a str,
    bindings: Vec<(&'a str, Expr)>,
    integrand: Expr,
    result: Expr,
    residuals: Vec<[Expr; 3]>,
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
    let &[index, integrand, result, bindings, residuals] = tuple(ctx, e)? else {
        return Err(unsupported("invalid Rubi replay step"));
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
    let Some(citation) = rule
        .record(OSRDomain::Real)
        .filter(|r| r.certified)
        .and_then(|r| r.theorem.as_deref())
    else {
        return Err(unsupported("the rule has no certified real OSR theorem"));
    };
    if !certificate.cites.iter().any(|c| c.0 == citation)
        || !citation.starts_with("OSR.")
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
    })
}

const V: &str = "cedar_v";
const T: &str = "cedar_t";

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
) -> Result<(String, String), Error> {
    let mut guards = Domain::default();
    let f_at = terms.value(f, T, &mut Domain::default())?;
    terms.value(f, V, &mut guards)?;
    let value = terms.value(value, V, &mut guards)?;
    Ok((derivative(&f_at, &value, T), region(T, &guards.all())))
}

fn env(terms: &mut Real<'_, '_>, step: &Step<'_>) -> Result<String, Error> {
    let mut domain = Domain::default();
    let entries = step
        .bindings
        .iter()
        .map(|&(name, expr)| {
            let value = terms.value(expr, "", &mut domain)?;
            Ok(format!("if cedar_key = \"{name}\" then {value} else "))
        })
        .collect::<Result<String, Error>>()?;
    if !domain.all().is_empty() {
        return Err(unsupported("a partial parameter in the OSR environment"));
    }
    Ok(format!("fun cedar_key : String => {entries}0"))
}

fn transport(out: &mut String, indent: &str, raw: &str) {
    writeln!(out, "{indent}apply Cedar.OSRReplay.transport ({raw})\n{indent}· filter_upwards [cedar_region] with cedar_v cedar_guard; cedar_osr_identity\n{indent}· cedar_osr_identity").unwrap();
}

fn step_proof(
    terms: &mut Real<'_, '_>,
    out: &mut String,
    index: usize,
    steps: &[Step<'_>],
) -> Result<(), Error> {
    let step = &steps[index];
    let (statement, domain) = rendered_derivative(terms, step.integrand, step.result)?;
    let env = env(terms, step)?;
    let cite = format!("{} \"{}\"", step.citation, step.rule);
    writeln!(
        out,
        "  have cedar_d{index} ({T} : ℝ) (cedar_region : {domain}) : {statement} := by"
    )
    .unwrap();
    writeln!(out, "    cedar_osr_cite {cite} as cedar_holds, cedar_rule").unwrap();
    writeln!(out, "    let cedar_env : String → ℝ := {env}").unwrap();
    writeln!(
        out,
        "    have cedar_point := Filter.Eventually.self_of_nhds cedar_region"
    )
    .unwrap();
    writeln!(out, "    have cedar_raw := cedar_holds cedar_env (by cedar_osr_reduce {cite} <;> norm_num <;> grind) {T} (by\n      filter_upwards [cedar_region] with cedar_v cedar_guard\n      cedar_osr_reduce {cite} <;> norm_num <;> grind)").unwrap();
    if step.residuals.is_empty() {
        writeln!(
            out,
            "    have cedar_deriv := cedar_raw.2\n    cedar_osr_reduce {cite} at cedar_deriv"
        )
        .unwrap();
    } else {
        let mut phi = String::new();
        let mut child_proofs = Vec::new();
        for (hole, &[f, value, at]) in step.residuals.iter().enumerate() {
            let primitive = terms.value(value, V, &mut Domain::default())?;
            write!(
                phi,
                "if cedar_key = (cedar_rule.integrals[{hole}]!).1 then {primitive} else "
            )
            .unwrap();
            let name = if let Some(child) = steps
                .iter()
                .enumerate()
                .skip(index + 1)
                .find(|(_, s)| s.integrand == f && s.result == value)
                .map(|(i, _)| i)
            {
                format!("cedar_d{child}")
            } else {
                // A rational/elementary algorithm may close a residual; do
                // not assume that the engine's candidate differentiates back.
                let name = format!("cedar_residual{hole}");
                let (claim, region) = rendered_derivative(terms, f, value)?;
                let proof = residual::differentiate(terms, value)?;
                writeln!(out, "    have {name} ({T} : ℝ) (cedar_region : {region}) : {claim} := by\n      have cedar_point := Filter.Eventually.self_of_nhds cedar_region").unwrap();
                transport(out, "      ", &proof);
                name
            };
            let at = terms.value(at, T, &mut Domain::default())?;
            child_proofs.push(format!("({name} {at} (by cedar_osr_region cedar_region))"));
        }
        writeln!(
            out,
            "    let cedar_phi : String → ℝ → ℝ := fun cedar_key cedar_v => {phi}0"
        )
        .unwrap();
        writeln!(out, "    have cedar_deriv := (cedar_raw.2 cedar_phi (by\n      intro cedar_hole cedar_mem\n      cedar_osr_reduce {cite} at cedar_mem\n      rcases cedar_mem with {}\n      all_goals cedar_osr_reduce {cite}\n      all_goals first {})).2", vec!["rfl"; step.residuals.len()].join(" | "), child_proofs.iter().map(|p| format!("| cedar_osr_residual {p} on cedar_region")).collect::<Vec<_>>().join(" ")).unwrap();
        writeln!(out, "    cedar_osr_reduce {cite} at cedar_deriv").unwrap();
    }
    transport(out, "    ", "cedar_deriv");
    Ok(())
}

/// Pull out constant factors and add certified summands, just as the Rubi
/// search does. `transport` later checks the equality with the actual answer.
fn compose(terms: &mut Real<'_, '_>, f: Expr, steps: &[Step<'_>]) -> Result<String, Error> {
    if let Some(i) = steps.iter().position(|s| s.integrand == f) {
        return Ok(format!("cedar_d{i} {T} (by cedar_osr_region cedar_region)"));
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
    let steps = tuple(ctx, trace)?
        .iter()
        .map(|&e| read(ctx, certificate, e))
        .collect::<Result<Vec<_>, _>>()?;
    if steps.is_empty() || steps.len() > 64 {
        return Err(unsupported("Rubi replay trace length"));
    }
    if certificate
        .cites
        .iter()
        .filter(|c| c.0.starts_with("OSR."))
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
    let mut proof = String::new();
    if guards.all() != guards.explicit {
        writeln!(
            proof,
            "  have cedar_region : {} := by cedar_osr_region cedar_region",
            region(T, &guards.all())
        )
        .unwrap();
    }
    proof.push_str("  have cedar_point := Filter.Eventually.self_of_nhds cedar_region\n");
    for i in (0..steps.len()).rev() {
        step_proof(&mut terms, &mut proof, i, &steps)?;
    }
    let raw = compose(&mut terms, f, &steps)?;
    transport(&mut proof, "  ", &raw);
    let parameters = terms
        .parameters
        .iter()
        .enumerate()
        .map(|(i, &e)| {
            let name = format!("cedar_param{i}");
            let mut binder = format!("({name} : ℝ) ");
            if let Some(sign) = terms.sign(e, &name)? {
                write!(binder, "(cedar_sign{i} : {sign}) ").unwrap();
            }
            Ok(binder)
        })
        .collect::<Result<String, Error>>()?;
    let make_claim = |guards: &[String]| LeanClaim {
        imports: vec![IMPORT.into()],
        statement: format!(
            "{parameters}({T} : ℝ) (cedar_region : {}) : {}",
            region(T, guards),
            derivative(&integrand, &primitive, T)
        ),
        proof: proof.clone(),
    };
    let all = guards.all();
    let whole = make_claim(&guards.explicit);
    // A whole proof must derive the real branch conditions; the fallback
    // states them explicitly and never upgrades the original certificate.
    let coverage = if all == guards.explicit {
        Coverage::Whole
    } else {
        Coverage::WithFallback(Box::new(make_claim(&all)))
    };
    Ok((whole, coverage))
}
