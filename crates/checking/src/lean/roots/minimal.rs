//! The minimal-polynomial and conversion claims. The payload may use a
//! modular irreducibility proof; Lean independently excludes rational roots.
use super::*;
pub(super) fn claim(ctx: &Ctx<'_>, p: &[Expr]) -> Result<LeanClaim, Error> {
    let &[e, x, result, ann, factor, _, ..] = p else {
        return Err(unsupported("algebraic witness"));
    };
    let mut values = Values::default();
    let z = format!("({} : ℂ)", values.value(ctx, e, false)?);
    let (ann, f) = (polynomial(ctx, ann)?, polynomial(ctx, factor)?);
    let mut rest = ann.clone();
    let mut power = 0;
    if !matches!(f.degree(), Some(1 | 2)) {
        return Err(unsupported("irreducibility above degree two"));
    }
    while !rest.is_zero() && rest.degree() >= f.degree() {
        let (quot, r) = rest
            .divide_with_remainder(&f, ctx.run())
            .map_err(|_| unsupported("annihilator division"))?;
        if !r.is_zero() {
            break;
        }
        power += 1;
        rest = quot;
    }
    let quadratic = f.degree() == Some(2);
    let (a, b, c) = (
        q(&f.coefficient(2)),
        q(&f.coefficient(1)),
        q(&f.coefficient(0)),
    );
    let irr = if quadratic {
        "exact Cedar.Replay.quadraticIrreducible _ _ _ (by norm_num) (by rw [Rat.isSquare_iff]; decide +kernel)"
    } else {
        "apply Polynomial.irreducible_of_degree_eq_one; compute_degree!"
    };
    let (f, ann, r) = (poly(&f, "ℚ"), poly(&ann, "ℚ"), poly(&rest, "ℚ"));
    let mut facts = vec![
        (format!("Irreducible {f}"), irr.into()),
        (format!("Polynomial.aeval {z} {ann} = 0"), EVAL.into()),
        (format!("{ann} = {f}^{power} * {r}"), ID.into()),
        (format!("Polynomial.aeval {z} {r} ≠ 0"), EVAL.into()),
        (
            format!(
                "Polynomial.aeval {z} {f} = 0 ∧ {f} * Polynomial.C {f}.leadingCoeff⁻¹ = minpoly ℚ {z}"
            ),
            format!(
                "exact Cedar.Rules.minimalPolynomialCertificate (box := {{{z}}}) (Set.mem_singleton _) fact1 fact2 (by simpa using fact3) fact0"
            ),
        ),
    ];
    if matches!(ctx.view(x)?,NodeView::Integer(i) if i.is_zero()) {
        let w = format!("({} : ℂ)", values.value(ctx, result, false)?);
        facts.push((format!("Polynomial.aeval {w} {f} = 0"), EVAL.into()));
        if quadratic {
            // The ball only proposes bounds. Lean checks containment for both
            // expressions and rules out the conjugate throughout the rectangle.
            let area = crate::checkers::roots::minimal::area(ctx, e, 48)?
                .ok_or_else(|| unsupported("no rational rectangle"))?;
            let region = format!(
                "({{u : ℂ | {} ≤ u.re ∧ u.re ≤ {} ∧ {} ≤ u.im ∧ u.im ≤ {}}} : Set ℂ)",
                q(&area.real_lower),
                q(&area.real_upper),
                q(&area.imaginary_lower),
                q(&area.imaginary_upper)
            );
            for v in [&z, &w] {
                facts.push((
                    format!("{v} ∈ {region}"),
                    format!(
                        "simp only [Set.mem_setOf_eq]; refine ⟨?_,?_,?_,?_⟩\nall_goals {}",
                        values.arithmetic()
                    ),
                ));
            }
            facts.push((
                format!("{z} = {w}"),
                format!(
                    "apply Cedar.Rules.toRootCertificate fact6 fact7 fact4.1 fact5
apply Cedar.Replay.quadraticUnique {a} {b} {c} _ {z} fact6 fact4.1
rintro y ⟨l,r,d,u⟩ h
have hz := fact6
simp only [Set.mem_setOf_eq] at hz
norm_num [Complex.ext_iff] at h
rcases hz with ⟨l',r',d',u'⟩
norm_num at l' r' d' u'
linarith"
                ),
            ));
        } else {
            facts.push((format!("{z} = {w}"),format!("refine Cedar.Rules.toRootCertificate (box := {{{z}}}) (Set.mem_singleton _) ?_ fact4.1 fact5 ?_
· simp only [Set.mem_singleton_iff] <;> {EVAL}
· exact ⟨_, ⟨Set.mem_singleton _,fact4.1⟩, fun _ h => Set.mem_singleton_iff.mp h.1⟩")));
        }
    }
    Ok(script(facts))
}
