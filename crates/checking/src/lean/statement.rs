//! Statements of claims about values that may be undefined, without
//! Lean's junk values: each side's definedness is spelled out.
//!
//! An expression is defined where every power `b ^ a` in it is
//! (`Verin.Rules.PowerDefined b a`: `b ≠ 0`, `a = 0`, or `0 < Re a`; for a
//! number `a` this is `b ≠ 0` when `a < 0` and nothing otherwise),
//! each `log x` needs `x ≠ 0`, each `tan x` needs `cos x ≠ 0`, and
//! every guard must hold. Two statement forms:
//!
//! - **Identity** (`expansion`, `factorization`, `cancellation`, and rewrite
//!   chains: the two sides are equal partial values): `(L ↔ R) ∧ (L₁ → … → Lₙ → left = right)`, where `L`
//!   and `R` are the conjunctions of the sides' definedness conditions;
//!   just `left = right` when neither side has any.
//! - **Construction step**: the input domain and the rule's conditions
//!   imply that the output is defined and that the values agree. A rewrite
//!   chain may not use a step until Lean has proved both conclusions.
//! - A piecewise value also requires each test reached to be defined, and
//!   requires only the selected branch's value to be defined.

/// A side of an equation: its term, guards stripped, and where it is
/// defined.
pub(crate) struct Side {
    pub(crate) term: String,
    pub(crate) defined: Vec<String>,
    /// Whether a definedness condition needs `Verin.Rules.PowerDefined`.
    pub(crate) uses_power_defined: bool,
}

pub(super) fn push(list: &mut Vec<String>, condition: String) {
    if !list.contains(&condition) {
        list.push(condition);
    }
}

/// `(c₁ ∧ c₂ ∧ …)`, or `True`.
pub(crate) fn conjunction(conditions: &[String]) -> String {
    if conditions.is_empty() {
        "True".into()
    } else {
        format!("({})", conditions.join(" ∧ "))
    }
}

/// Rewrites principal powers with integer exponents into monoid powers
/// and inverses (`x ^ (2 : ℂ)` to `x ^ 2`, `x ^ (-1 : ℂ)` to `x⁻¹`), for
/// `ring` and `field_simp`. Mathlib's lemmas hold for every base.
pub(crate) const POWERS: &str = "Complex.cpow_ofNat, Complex.cpow_neg, Complex.cpow_one, \
     Complex.cpow_zero, Complex.cpow_natCast, Complex.cpow_intCast";

/// Casts of real terms used by the complex rule library. This direction
/// never turns a complex log of an arbitrary real into a real log.
pub(super) const REAL_CASTS: &str = "Complex.ofReal_add, Complex.ofReal_mul, \
    Complex.ofReal_sin, Complex.ofReal_cos, Complex.ofReal_sinh, Complex.ofReal_cosh, \
    Complex.ofReal_exp, Complex.ofReal_tan, Complex.ofReal_log";

/// Closes `left = right` given nonzero denominators in context (one line).
/// `grind` discharges nonzero factors the hypotheses imply (`y - 1 ≠ 0`
/// from `y ≠ 1`). `ring1`, not `ring`: `ring` falls back to `ring_nf` without failing, so
/// `first` would stop at it.
pub(crate) fn identity_tactic() -> String {
    "first | ring1 | (push_cast; ring1) | (field_simp; done) | (field_simp; ring1) \
     | (push_cast; field_simp; done) | (push_cast; field_simp; ring1) \
     | (field_simp (disch := grind); done) | (field_simp (disch := grind); ring1) \
     | (push_cast; field_simp (disch := grind); done) \
     | (push_cast; field_simp (disch := grind); ring1)"
        .into()
}

/// Proves side conditions (a conjunction of them) from those in context.
pub(crate) fn conditions_tactic() -> String {
    format!(
        "first | assumption | (simp_all only [mul_ne_zero_iff, Complex.ofReal_ne_zero]; first | done | grind) \
         | (simp_all; done) | grind | (simp_all [Verin.Rules.PowerDefined]; done) \
         | (simp only [{POWERS}, {REAL_CASTS}] at *; grind) \
         | (norm_num at *; grind)"
    )
}

/// Introduces `verin_<prefix>1 …` for `count` hypotheses.
pub(crate) fn names(prefix: &str, count: usize) -> Vec<String> {
    (1..=count).map(|i| format!("verin_{prefix}{i}")).collect()
}

/// `⟨a, b, …⟩` (or the single name, or `trivial`).
pub(crate) fn anonymous(names: &[String]) -> String {
    match names {
        [] => "trivial".into(),
        [one] => one.clone(),
        _ => format!("⟨{}⟩", names.join(", ")),
    }
}
