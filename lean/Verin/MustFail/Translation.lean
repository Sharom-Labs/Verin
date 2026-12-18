module

public import Verin.Verified.Translation.Preservation

/-! Counterexamples to dropping a nested domain, using a real logarithm
    across the cut, and accepting a partial guard under negation. -/
public section
namespace Verin.MustFail
open Aeneas.Std verin_lean.translation.core Verin.Verified.Translation

/-- Even a total outer function must retain its argument's log pole. -/
theorem translationDroppedPole (i : Usize) (v : Ast) :
    ¬ PreservesMeaning ⟨fun _ => 0, fun _ => .real 0⟩
      (.mk (.Apply .Sin (.mk (.Apply .Log (.mk (.Literal i false) true)) false)) false)
      .Empty ⟨v, .Empty⟩ := by
  intro h
  simpa [targetDomain, sourceDomain, sourceDefined, sourceValue, astProps, AllTrue] using h.2.1

/-- A real argument is not enough to justify a real log. At −1 the
    principal value has imaginary part π, whereas any real cast has zero. -/
theorem translationWrongLog (i : Usize) :
    ¬ PreservesMeaning ⟨fun _ => -1, fun _ => .real 0⟩
      (.mk (.Apply .Log (.mk (.Literal i true) false)) false) .Empty
      ⟨.Cast (.Apply .Log .Real (.Literal i .Real)), .Empty⟩ := by
  intro h
  have bad := h.2.2 (by simp [sourceDomain, sourceDefined, sourceValue, sourceProps, AllTrue])
  simp [astValue, realFunction, sourceValue, complexFunction, Complex.log_neg_one] at bad

/-- Negation must not turn undefined membership into a true proposition.
    Check the refusal at the extracted entry point, for any payload. -/
theorem translationPartialNegation (i : Usize) (a : Expr) :
    translate a (.One (.Not (.Member (.mk (.Apply .Log (.mk (.Literal i false) true)) false) .Reals))) =
      .ok none := by
  have pole : total (.mk (.Apply .Log (.mk (.Literal i false) true)) false) = .ok false := by
    simp [total, domains, value, joined]
  simp [translate, conditions, condition, pole]

end Verin.MustFail
