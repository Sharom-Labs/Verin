module
public import Verin.Verified.Checking.Evaluation
import Verin.Rules.Products

/-! Algebra of partial fractions, independent of the Rust representation. -/
@[expose] public noncomputable section
namespace Verin.Verified.Checking.Reading
local instance (p : Prop) : Decidable p := Classical.propDecidable p
open verin_checking.core.closed

/-- Give a numeric meaning only when its domain condition holds. -/
def present (defined : Prop) (x : ℂ) : Meaning :=
  if defined then .number x else .undefined

@[simp] theorem present_numeric (defined : Prop) (x : ℂ) :
    numeric (present defined x) ≠ none ↔ defined := by
  by_cases h : defined <;> simp [present, h, numeric]

@[simp] theorem present_numeric_value {defined : Prop} (x : ℂ) (h : defined) :
    numeric (present defined x) = some x := by simp [present, h, numeric]

theorem present_congr {p q : Prop} {x y : ℂ} (domain : p ↔ q) (value : q → x = y) :
    present p x = present q y := by
  by_cases h : q
  · simp [present, h, domain.mpr h, value h]
  · have hp : ¬p := fun hp => h (domain.mp hp)
    simp only [present, ite_eq_right hp, ite_eq_right h]

/-- Cross multiplication preserves both strict argument domains. -/
theorem add_present (p q : Prop) (n d m e : ℂ) :
    combine .Add (present (p ∧ d ≠ 0) (n / d)) (present (q ∧ e ≠ 0) (m / e)) =
      present ((p ∧ q) ∧ d * e ≠ 0) ((n * e + m * d) / (d * e)) := by
  by_cases a : p ∧ d ≠ 0 <;> by_cases b : q ∧ e ≠ 0
  · have both := And.intro (And.intro a.1 b.1) (mul_ne_zero a.2 b.2)
    simp only [present, ite_eq_left a, ite_eq_left b, ite_eq_left both, combine, interpret]
    congr 1
    simpa only [mul_comm d m] using div_add_div n m a.2 b.2
  all_goals
    have bad : ¬ ((p ∧ q) ∧ d * e ≠ 0) := by
      simp only [mul_ne_zero_iff]
      tauto
    simp only [present, ite_eq_right bad]
    simp [a, b, combine, absent]

theorem mul_present (p q : Prop) (n d m e : ℂ) :
    combine .Multiply (present (p ∧ d ≠ 0) (n / d)) (present (q ∧ e ≠ 0) (m / e)) =
      present ((p ∧ q) ∧ d * e ≠ 0) ((n * m) / (d * e)) := by
  by_cases a : p ∧ d ≠ 0 <;> by_cases b : q ∧ e ≠ 0
  · have both := And.intro (And.intro a.1 b.1) (mul_ne_zero a.2 b.2)
    simp only [present, ite_eq_left a, ite_eq_left b, ite_eq_left both, combine, interpret, div_mul_div_comm]
  all_goals
    have bad : ¬ ((p ∧ q) ∧ d * e ≠ 0) := by
      simp only [mul_ne_zero_iff]
      tauto
    simp only [present, ite_eq_right bad]
    simp [a, b, combine, absent]

theorem pow_present (root : Option verin_arithmetic.rational.Rational) (p : Prop)
    (n d : ℂ) (k : ℕ) :
    combine (.Power root) (present (p ∧ d ≠ 0) (n / d)) (.number ((k : ℤ) : ℂ)) =
      present (p ∧ d ≠ 0) (n^k / d^k) := by
  by_cases h : p ∧ d ≠ 0
  · have domain : Verin.Rules.PowerDefined (n / d) ((k : ℤ) : ℂ) :=
      (Verin.Rules.integerDomain _ _).2 (.inr (Int.natCast_nonneg k))
    simp only [present, ite_eq_left h, combine, interpret, ite_eq_left domain,
      Complex.cpow_intCast, zpow_natCast, div_pow]
  · simp [present, h, combine, absent]

theorem inv_pow_present (root : Option verin_arithmetic.rational.Rational) (p : Prop)
    (n d : ℂ) (k : ℕ) (positive : k > 0) :
    combine (.Power root) (present (p ∧ d ≠ 0) (n / d)) (.number ((-(k : ℤ)) : ℂ)) =
      present (p ∧ d ≠ 0 ∧ n ≠ 0) (d^k / n^k) := by
  by_cases h : p ∧ d ≠ 0
  · have neg : ¬ 0 ≤ -(k : ℤ) := by omega
    have domain := Verin.Rules.integerDomain (n / d) (-(k : ℤ))
    simp only [neg, or_false, div_ne_zero_iff, Int.cast_neg] at domain
    rw [present, ite_eq_left h, combine, interpret, domain, present]
    simp only [h.1, true_and, ← Int.cast_neg, Complex.cpow_intCast,
      zpow_neg, zpow_natCast, div_pow, inv_div]
    by_cases hn : n = 0 <;> simp [hn, h.2]
  · have bad : ¬ (p ∧ d ≠ 0 ∧ n ≠ 0) := by tauto
    simp [present, h, bad, combine, absent]
