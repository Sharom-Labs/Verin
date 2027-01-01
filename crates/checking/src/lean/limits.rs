//! Finite rational-function limits at either real infinity. Lean checks
//! the reversal identities, eventual definedness and the actual answer.
use super::polynomial::binds;
use super::terms::{require_scalar_variable, unsupported};
use crate::checkers::polynomial::reading::Atoms;
use crate::checkers::roots::reading::number;
use verin_kernel::{BuiltinFunction, Certificate, Ctx, Error, NodeView, Rational};
use verin_lean::LeanClaim;

fn scalar(q: &Rational) -> String {
    format!("({} / {} : ℝ)", q.numerator(), q.denominator())
}

/// A proof that `fun t => c₁ * t^k₁ + c₂ * t^k₂ + …` is continuous, built
/// from its terms (the sum associates to the left, as Lean parses it).
/// Direct, so Lean checks it instead of searching for it with `fun_prop`.
fn continuity(exponents: &[u32]) -> String {
    let term = |k: u32| format!("(continuous_const.mul (continuous_pow {k}))");
    let Some((&first, rest)) = exponents.split_first() else {
        return "continuous_const".into();
    };
    let mut proof = term(first);
    for &k in rest {
        proof = format!("({proof}.add {})", term(k));
    }
    proof
}

pub(super) fn claim(ctx: &Ctx<'_>, c: &Certificate) -> Result<LeanClaim, Error> {
    binds(ctx, c, &c.payload)?;
    let &[f, x, to, side, result] = c.payload.as_slice() else {
        return Err(unsupported("limit payload"));
    };
    require_scalar_variable(ctx, x)?;
    if !matches!(ctx.view(side)?, NodeView::Integer(n) if n.to_i64() == Some(0)) {
        return Err(unsupported(
            "expected a limit along the real axis at infinity",
        ));
    }
    let direction = match ctx.view(to)? {
        NodeView::Call {
            function,
            arguments: [],
        } if function == BuiltinFunction::Infinity.id() => "atTop",
        NodeView::Call {
            function,
            arguments: [],
        } if function == BuiltinFunction::NegativeInfinity.id() => "atBot",
        _ => return Err(unsupported("expected positive or negative infinity")),
    };
    let answer = scalar(&number(ctx, result)?.ok_or_else(|| unsupported("non-rational limit"))?);
    let atoms = Atoms::of(ctx, &[f])?;
    if atoms.list != [x] {
        return Err(unsupported("expected a univariate rational function"));
    }
    let reading = atoms
        .read(ctx, f)?
        .ok_or_else(|| unsupported("rational function too large"))?;
    // Nested reciprocals can lose domain conditions in a single quotient.
    if reading
        .nonzero
        .iter()
        .any(|g| !g.is_one() && g != &reading.denominator)
    {
        return Err(unsupported("extra rational-function guards"));
    }
    let d = reading
        .denominator
        .terms()
        .map(|(m, _)| m[0])
        .max()
        .ok_or_else(|| unsupported("zero polynomial denominator"))?;
    let mut polys = Vec::new();
    for g in [&reading.numerator, &reading.denominator] {
        let mut direct = vec![];
        let mut reversed = vec![];
        let mut exponents = vec![];
        for (m, a) in g.terms() {
            if !a.imaginary.is_zero() || m[0] > d {
                return Err(unsupported("non-real coefficient or pole at infinity"));
            }
            let k = m[0];
            let q = scalar(&a.real);
            direct.push(format!("{q} * x^{k}"));
            reversed.push(format!("{q} * t^{}", d - k));
            exponents.push(d - k);
        }
        if direct.is_empty() {
            direct.push("0".into());
            reversed.push("0".into());
        }
        polys.push((
            format!("({})", direct.join(" + ")),
            reversed.join(" + "),
            continuity(&exponents),
        ));
    }
    let (p, a, continuous_a) = &polys[0];
    let (q, b, continuous_b) = &polys[1];
    Ok(LeanClaim {
        imports: vec![
            "Verin.Rules.Limits".into(),
            "Mathlib.Tactic.FieldSimp".into(),
        ],
        statement: format!(
            ":\n    (Filter.Eventually (fun x : ℝ => {q} ≠ 0) Filter.{direction}) ∧\n    Filter.Tendsto (fun x : ℝ => {p} / {q}) Filter.{direction} (nhds {answer})"
        ),
        proof: format!(
            "  refine Verin.Rules.limitRational (p := fun x => {p}) (q := fun x => {q})
    tendsto_inv_{direction}_zero (Filter.eventually_ne_{direction} 0) {d}
    (fun t => {a}) (fun t => {b}) {continuous_a}.continuousAt {continuous_b}.continuousAt
    (by norm_num) ?_ ?_ (by norm_num)
  all_goals intro x hx; field_simp <;> ring1\n"
        ),
    })
}
