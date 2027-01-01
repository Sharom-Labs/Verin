module
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

/-! Real solutions of polynomial equations over `ℂ`. Verin states every
equation over `ℂ`; a real unknown has imaginary part 0. -/
public section
namespace Verin.Replay
open scoped ComplexOrder ComplexConjugate

/-- The principal root of a nonnegative real number is real. -/
theorem realRoot {w : ℂ} (h : 0 ≤ w) (n : ℕ) :
    conj (w ^ ((n : ℂ)⁻¹)) = w ^ ((n : ℂ)⁻¹) := by
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp h
  have hw : w = (w.re : ℂ) := Complex.ext rfl hi.symm
  rw [hw, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_cpow hr]
  exact Complex.conj_ofReal _

/-- A real quadratic with a negative discriminant has no real root. -/
theorem noRealRoot {a b c x : ℂ} (ha : conj a = a) (hb : conj b = b) (hc : conj c = c)
    (hx : conj x = x) (h : b ^ 2 - 4 * a * c < 0) : a * x ^ 2 + b * x + c ≠ 0 := by
  rw [Complex.conj_eq_iff_real] at ha hb hc hx
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  obtain ⟨c, rfl⟩ := hc
  obtain ⟨x, rfl⟩ := hx
  norm_cast at h ⊢
  intro hz
  have square : (2 * a * x + b) ^ 2 = b ^ 2 - 4 * a * c := by
    linear_combination 4 * a * hz
  linarith [sq_nonneg (2 * a * x + b)]

/-- The sign of a real number, as a case distinction over `ℂ`. -/
theorem signOfReal {z : ℂ} (h : conj z = z) :
    (z > 0 ∨ z = 0 ∨ z < 0) ∧ ¬(z > 0 ∧ z = 0) ∧ ¬(z < 0 ∧ z = 0) ∧ ¬(z > 0 ∧ z < 0) := by
  refine ⟨?_, fun h => h.1.ne' h.2, fun h => h.1.ne h.2, fun h => lt_asymm h.1 h.2⟩
  obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.mp h
  norm_cast
  rcases lt_trichotomy r 0 with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h

end Verin.Replay
