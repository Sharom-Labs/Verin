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
        "exact Verin.Replay.quadraticIrreducible _ _ _ (by norm_num) (by rw [Rat.isSquare_iff]; decide +kernel)"
    } else {
        "apply Polynomial.irreducible_of_degree_eq_one; compute_degree!"
    };
    let normal = if matches!(ctx.view(x)?, NodeView::Symbol(_)) {
        Some(normalization(ctx, x, result, &f)?)
    } else {
        None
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
                "exact Verin.Rules.minimalPolynomialCertificate (box := {{{z}}}) (Set.mem_singleton _) fact1 fact2 (by simpa using fact3) fact0"
            ),
        ),
    ];
    if let Some(normal) = normal {
        // `minimal_polynomial`: the result is `f`, in its promised form.
        for (proposition, tactic) in normal {
            facts.push((proposition.replace("{f}", &f), tactic.replace("{f}", &f)));
        }
    } else if matches!(ctx.view(x)?,NodeView::Integer(i) if i.is_zero()) {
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
                    "apply Verin.Rules.toRootCertificate fact6 fact7 fact4.1 fact5
apply Verin.Replay.quadraticUnique {a} {b} {c} _ {z} fact6 fact4.1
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
            facts.push((format!("{z} = {w}"),format!("refine Verin.Rules.toRootCertificate (box := {{{z}}}) (Set.mem_singleton _) ?_ fact4.1 fact5 ?_
· simp only [Set.mem_singleton_iff] <;> {EVAL}
· exact ⟨_, ⟨Set.mem_singleton _,fact4.1⟩, fun _ h => Set.mem_singleton_iff.mp h.1⟩")));
        }
    } else {
        return Err(unsupported("algebraic value variable"));
    }
    Ok(script(facts))
}

/// `(g, a, b)` with `a x + b y = g = gcd(x, y) ≥ 0`.
fn extended_gcd(x: i128, y: i128) -> (i128, i128, i128) {
    let (mut r0, mut r1, mut s0, mut s1, mut t0, mut t1) = (x, y, 1, 0, 0, 1);
    while r1 != 0 {
        let q = r0 / r1;
        (r0, r1) = (r1, r0 - q * r1);
        (s0, s1) = (s1, s0 - q * s1);
        (t0, t1) = (t1, t0 - q * t1);
    }
    if r0 < 0 {
        (-r0, -s0, -t0)
    } else {
        (r0, s0, t0)
    }
}

/// The propositions (with `{f}` for the factor) that the result is the
/// factor, in the form `minimal_polynomial` promises: a primitive integer
/// polynomial with positive leading coefficient. `minpoly` fixes the
/// factor only up to a nonzero rational multiple.
fn normalization(
    ctx: &Ctx<'_>,
    x: Expr,
    result: Expr,
    f: &P,
) -> Result<Vec<(String, String)>, Error> {
    let mut coefficients = vec![];
    for c in f.coefficients() {
        match c.numerator().to_i64() {
            Some(n) if c.is_integer() => coefficients.push(i128::from(n)),
            _ => {
                return Err(unsupported(
                    "a minimal polynomial with large or fractional coefficients",
                ));
            }
        }
    }
    let degree = f
        .degree()
        .ok_or_else(|| unsupported("zero minimal polynomial"))?;
    if coefficients[degree] <= 0 {
        return Err(unsupported(
            "a minimal polynomial with nonpositive leading coefficient",
        ));
    }
    // Bézout: Σ uᵢ cᵢ = 1 exactly when the content is 1.
    let mut gcd = 0;
    let mut bezout: Vec<i128> = vec![];
    for &c in &coefficients {
        let (g, a, b) = extended_gcd(gcd, c);
        for u in &mut bezout {
            *u *= a;
        }
        bezout.push(b);
        gcd = g;
    }
    if gcd != 1 {
        return Err(unsupported("a minimal polynomial that is not primitive"));
    }
    let mut terms = crate::lean::terms::Terms::new(ctx);
    let local = terms.local(x, 0)?;
    let side = terms.side(result)?;
    terms.release(x);
    if !side.defined.is_empty() || !terms.variables.is_empty() {
        return Err(unsupported(
            "a minimal polynomial with parameters or conditions",
        ));
    }
    let g = poly(f, "ℤ");
    let powers = crate::lean::statement::POWERS;
    let coefficient_lemmas = "Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_X";
    let mut primitive =
        String::from("intro verin_d verin_divides\nobtain ⟨verin_q, verin_h⟩ := verin_divides\n");
    let mut combination = vec![];
    let mut cofactor = vec![];
    for (i, (&c, &u)) in coefficients.iter().zip(&bezout).enumerate() {
        if u == 0 {
            continue;
        }
        primitive.push_str(&format!(
            "have verin_c{i} : ({c} : ℤ) = verin_d * verin_q.coeff {i} := by
  have verin_at := congrArg (fun p : Polynomial ℤ => p.coeff {i}) verin_h
  simp [{coefficient_lemmas}] at verin_at
  linarith
"
        ));
        combination.push(format!("({}) * verin_c{i}", -u));
        cofactor.push(format!("({u}) * verin_q.coeff {i}"));
    }
    primitive.push_str(&format!(
        "exact IsUnit.of_mul_eq_one (a := verin_d) ({}) (by linear_combination {})",
        cofactor.join(" + "),
        combination.join(" + ")
    ));
    Ok(vec![
        (
            format!(
                "∀ {local} : ℂ, {} = Polynomial.aeval {local} {{f}}",
                side.term
            ),
            format!(
                "intro {local}
(try simp only [{powers}])
simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
push_cast
ring1"
            ),
        ),
        (
            format!("Polynomial.map (Int.castRingHom ℚ) {g} = {{f}}"),
            "apply Polynomial.funext
intro t
first | (simp [Polynomial.eval_map]; done) | (simp [Polynomial.eval_map]; ring1)"
                .into(),
        ),
        (
            format!("0 < Polynomial.leadingCoeff {g}"),
            format!(
                "rw [Polynomial.leadingCoeff, show Polynomial.natDegree {g} = {degree} by compute_degree!]
simp [{coefficient_lemmas}]"
            ),
        ),
        (format!("Polynomial.IsPrimitive {g}"), primitive),
    ])
}
