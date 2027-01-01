//! The exact jet proposes only the first term. Reprove the error order
//! in Lean and derive the limit there; do not trust the proposed sign.
use super::*;
use crate::checkers::derivatives::series::exact_leading;
const RIGHT: &str = "(nhdsWithin (0:ℝ) (Set.Ioi 0))";

// Same arithmetic syntax in the real target. The proof also requires the
// original principal complex expression to equal this cast eventually.
fn real(raw: &str) -> String {
    raw.replace("Complex.", "Real.").replace("ℂ", "ℝ")
}

pub(in crate::lean) fn limit(ctx: &Ctx<'_>, c: &Certificate) -> Result<LeanClaim, Error> {
    binds(ctx, c, &c.payload)?;
    let &[f, x, at, side, y] = c.payload.as_slice() else {
        return Err(unsupported("limit payload"));
    };
    require_scalar_variable(ctx, x)?;
    let side = number(ctx, side)?.ok_or_else(|| unsupported("limit side"))?;
    let side = whole(&side)?;
    let lead = exact_leading(ctx, f, x, at, side, None)?
        .ok_or_else(|| unsupported("no verified leading term"))?;
    let &[(k, coefficient)] = lead.by_log_power.as_slice() else {
        return Err(unsupported("multiple leading log powers"));
    };
    let coefficient = number(ctx, coefficient)?.ok_or_else(|| unsupported("symbolic limit"))?;
    let e = lead.exponent;
    // A rational point (from the side) or an infinity; anything else is
    // refused, never read as a limit at zero.
    let (center, direction) = match (number(ctx, at)?, ctx.view(at)?) {
        (Some(center), _) => (center, side),
        (
            None,
            NodeView::Call {
                function,
                arguments: [],
            },
        ) if function == B::Infinity.id() => (Q::ZERO, 2),
        (
            None,
            NodeView::Call {
                function,
                arguments: [],
            },
        ) if function == B::NegativeInfinity.id() => (Q::ZERO, -2),
        _ => return Err(unsupported("limit point")),
    };
    if !(-1..=1).contains(&side) || (direction.abs() == 2 && side != 0) {
        return Err(unsupported("limit side"));
    }
    let path = Path {
        x,
        center,
        side: direction,
    };
    let mut script = Script::new(ctx, &path);
    let input = script.read(f)?;
    if !script.params.is_empty() {
        return Err(unsupported("limit parameters"));
    }
    let target = number(ctx, y)?;
    let (statement, steps) = if direction == 0 {
        // Two-sided complex convergence: a positive error order controls
        // every direction, not just the two real rays.
        let answer = scalar(&target.ok_or_else(|| unsupported("unbounded complex limit"))?);
        let r = if e.signum() > 0 { e } else { Q::ONE };
        let Proof {
            domain, mut steps, ..
        } = script.proof(&input, &[(Q::ZERO, answer.clone())], &r, 0)?;
        let raw = &input.raw;
        steps.push_str(&format!("refine ⟨domain, ?_⟩
apply Verin.Rules.seriesFinite (F := fun t => {raw}) (t := id) (r := {}) Filter.tendsto_id (by norm_num)
simpa only [Verin.Rules.SeriesError,id_eq,mul_one] using bound",scalar(&r)));
        (
            format!(
                ":\n    {domain} ∧ Filter.Tendsto (fun t : ℂ => {raw}) {NE} (nhds ({answer} : ℂ))"
            ),
            steps,
        )
    } else {
        let coeff = scalar(&coefficient);
        let term = if k == 0 {
            coeff.clone()
        } else {
            format!("({coeff} * (Complex.log t)^{k})")
        };
        let r = e.add(&Q::ONE, ctx.run())?;
        let Proof {
            domain,
            error,
            mut steps,
        } = script.proof(&input, &[(e.clone(), term)], &r, 0)?;
        let exp = scalar(&e);
        let re = real(&input.raw);
        let eq = format!(
            "Filter.Eventually (fun t : ℝ => (fun t : ℂ => {}) t = (({re} : ℝ) : ℂ)) {RIGHT}",
            input.raw
        );
        steps.push_str(&format!("have realPath : {eq} := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht h1
  change 0 < t at ht
  change t < 1 at h1
  norm_num [Complex.ofReal_exp, Complex.ofReal_sin, Complex.ofReal_cos, Complex.ofReal_cpow ht.le, Complex.ofReal_log ht.le, Complex.ofReal_log (show 0 ≤ 1 + t by linarith), Complex.ofReal_log (show 0 ≤ 1 + -t by linarith)]
have small := Verin.Rules.seriesLeading (F := {error}) (f := fun t => {re}) (c := {coeff}) (e := {exp}) (k := {k}) (r := {}) (by norm_num) (by
  filter_upwards [realPath,self_mem_nhdsWithin] with t hv ht
  change 0 < t at ht
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_log ht.le,Complex.ofReal_cpow ht.le,← hv]
  norm_num [Complex.cpow_neg, Complex.cpow_ofNat] <;> ring1) bound
have lead := Verin.Rules.limitLeadingTerm small
refine ⟨domain,realPath,?_⟩\n",scalar(&r)));
        let (raw, source) = if direction.abs() == 2 {
            let positive = direction == 2;
            let original = Path {
                x,
                center: Q::ZERO,
                side: 1,
            };
            let raw = real(&Script::new(ctx, &original).read(f)?.raw);
            let leg = if positive { 1 } else { 2 };
            steps.push_str(&format!(
                "apply (Verin.Rules.limitAtInfinity (f := fun t => {raw})).{leg}\n"
            ));
            (
                raw,
                if positive {
                    "Filter.atTop"
                } else {
                    "Filter.atBot"
                },
            )
        } else {
            (re, RIGHT)
        };
        let dest = if let Some(y) = target {
            if e.signum() > 0 {
                steps.push_str("simpa using lead.1 (by norm_num)")
            } else {
                steps.push_str("simpa using lead.2.1 (by norm_num) (by norm_num)")
            }
            format!("(nhds ({} : ℝ))", scalar(&y))
        } else {
            let NodeView::Call {
                function,
                arguments: [],
            } = ctx.view(y)?
            else {
                return Err(unsupported("non-numeric limit"));
            };
            // Only normalize the sign, never the function in the limit.
            steps.push_str("rcases lead.2.2 (by norm_num) (by norm_num) with ⟨hp,h⟩ | ⟨hn,h⟩\n");
            if function == B::Infinity.id() {
                steps.push_str("· exact h\n· norm_num at hn");
                "Filter.atTop".into()
            } else if function == B::NegativeInfinity.id() {
                steps.push_str("· norm_num at hp\n· exact h");
                "Filter.atBot".into()
            } else {
                return Err(unsupported("unknown limit direction"));
            }
        };
        (
            format!(
                ":\n    {domain} ∧ {eq} ∧\n    Filter.Tendsto (fun t : ℝ => {raw}) {source} {dest}"
            ),
            steps,
        )
    };
    Ok(LeanClaim {
        imports: imports(),
        statement,
        proof: indent(&steps),
    })
}
