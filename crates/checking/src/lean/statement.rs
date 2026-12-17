//! Statements of claims about values that may be undefined, without
//! Lean's junk values: each side's definedness is spelled out.
//!
//! An expression is defined where every power `b ^ a` in it is
//! (`Cedar.Rules.PowerDefined b a`: `b ≠ 0`, `a = 0`, or `0 < Re a`; for a
//! number `a` this is `b ≠ 0` when `a < 0` and nothing otherwise),
//! each `log x` needs `x ≠ 0`, each `tan x` needs `cos x ≠ 0`, and
//! every guard must hold. Two statement forms:
//!
//! - **Identity** (`expansion`, `factorization`, `simplify`: the two sides are equal
//!   partial values): `(L ↔ R) ∧ (L₁ → … → Lₙ → left = right)`, where `L`
//!   and `R` are the conjunctions of the sides' definedness conditions;
//!   just `left = right` when neither side has any.
//! - **Claim** (a certificate's claim `G ⊢ left = right`, as
//!   `check_claim` reads it): `G₁ → … → [P →] L₁ → … → Lₙ → (R ∧ left =
//!   right)`: where the guards (and a premise) hold and the left side is
//!   defined, the right side is defined and equal to it.

use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, FunctionId, NodeView};

use super::terms::{Terms, unsupported};

/// A side of an equation: its term, guards stripped, and where it is
/// defined.
pub(crate) struct Side {
    pub(crate) term: String,
    pub(crate) defined: Vec<String>,
    /// Whether a definedness condition needs `Cedar.Rules.PowerDefined`.
    pub(crate) uses_power_defined: bool,
}

pub(crate) fn side(terms: &mut Terms<'_, '_>, ctx: &Ctx<'_>, e: Expr) -> Result<Side, Error> {
    let mut side = Side {
        term: String::new(),
        defined: Vec::new(),
        uses_power_defined: false,
    };
    let value = match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => {
            for &condition in conditions {
                push(&mut side.defined, terms.condition(condition)?);
            }
            value
        }
        _ => e,
    };
    definedness(terms, ctx, value, &mut side)?;
    side.term = terms.value(value)?;
    Ok(side)
}

pub(super) fn push(list: &mut Vec<String>, condition: String) {
    if !list.contains(&condition) {
        list.push(condition);
    }
}

/// A relational guard with a partial operand needs a model of partial
/// propositions (in particular under `Not`). Decline rather than translating
/// it as a proposition about Mathlib's totalized value.
pub(super) fn require_total(
    terms: &mut Terms<'_, '_>,
    ctx: &Ctx<'_>,
    operands: &[Expr],
) -> Result<(), Error> {
    for &operand in operands {
        if !side(terms, ctx, operand)?.defined.is_empty() {
            return Err(unsupported("a guard with a partial operand"));
        }
    }
    Ok(())
}

fn definedness(
    terms: &mut Terms<'_, '_>,
    ctx: &Ctx<'_>,
    e: Expr,
    side: &mut Side,
) -> Result<(), Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(());
    };
    call_definedness(terms, ctx, function, arguments, side)
}

/// Step inputs are raw calls, not rebuilt (which could apply the step itself).
pub(super) fn call_side(
    terms: &mut Terms<'_, '_>,
    ctx: &Ctx<'_>,
    function: FunctionId,
    arguments: &[Expr],
) -> Result<Side, Error> {
    let mut side = Side {
        term: terms.call(function, arguments)?,
        defined: Vec::new(),
        uses_power_defined: false,
    };
    call_definedness(terms, ctx, function, arguments, &mut side)?;
    Ok(side)
}

fn call_definedness(
    terms: &mut Terms<'_, '_>,
    ctx: &Ctx<'_>,
    function: FunctionId,
    arguments: &[Expr],
    side: &mut Side,
) -> Result<(), Error> {
    for &argument in arguments {
        definedness(terms, ctx, argument, side)?;
    }
    if function == BuiltinFunction::Log.id() || function == BuiltinFunction::Tan.id() {
        let &[argument] = arguments else {
            return Err(unsupported("a partial function without one argument"));
        };
        let term = if function == BuiltinFunction::Log.id() {
            terms.value(argument)?
        } else {
            terms.call(BuiltinFunction::Cos.id(), arguments)?
        };
        push(&mut side.defined, format!("({term} ≠ 0)"));
    }
    if function != BuiltinFunction::Power.id() {
        return Ok(());
    }
    let &[base, exponent] = arguments else {
        return Err(unsupported("a power without two arguments"));
    };
    let sign = match ctx.view(exponent)? {
        NodeView::Integer(n) => Some(n.is_negative()),
        NodeView::Rational(q) => Some(q.numerator().is_negative()),
        _ => None,
    };
    match sign {
        Some(false) => {}
        Some(true) => {
            let base = terms.value(base)?;
            push(&mut side.defined, format!("({base} ≠ 0)"));
        }
        None => {
            let (base, exponent) = (terms.value(base)?, terms.value(exponent)?);
            push(
                &mut side.defined,
                format!("(Cedar.Rules.PowerDefined {base} {exponent})"),
            );
            side.uses_power_defined = true;
        }
    }
    Ok(())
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
         | grind | (simp only [{POWERS}, {REAL_CASTS}] at *; grind) \
         | (norm_num at *; grind)"
    )
}

/// Introduces `cedar_<prefix>1 …` for `count` hypotheses.
pub(crate) fn names(prefix: &str, count: usize) -> Vec<String> {
    (1..=count).map(|i| format!("cedar_{prefix}{i}")).collect()
}

/// `⟨a, b, …⟩` (or the single name, or `trivial`).
pub(crate) fn anonymous(names: &[String]) -> String {
    match names {
        [] => "trivial".into(),
        [one] => one.clone(),
        _ => format!("⟨{}⟩", names.join(", ")),
    }
}
