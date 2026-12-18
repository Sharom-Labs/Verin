module
public import Verin.Rules.Products
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Principal-power identities used by the monomial reader. A zero base
    is not a multiplicative-group element: combining exponents there
    requires both exponents to be nonnegative. -/
@[expose] public noncomputable section
namespace Verin.Verified.Checking.Units
open Verin.Rules

abbrev Exponent := ℚ

def pow (x : ℂ) (p : Exponent) : ℂ := x ^ (p : ℂ)

def Nonnegative (z : ℂ) : Prop := ∃ r : ℝ, 0 ≤ r ∧ (r : ℂ) = z

theorem power_domain (x : ℂ) (p : Exponent) (h : x ≠ 0 ∨ 0 ≤ p) :
    PowerDefined x (p : ℂ) := by
  rcases h with h | h
  · exact .inl h
  · exact_mod_cast nonnegativeDomain x (p : ℝ) (by exact_mod_cast h)

@[simp] theorem pow_one (x : ℂ) : pow x 1 = x := by simp [pow]
@[simp] theorem pow_zero (x : ℂ) : pow x 0 = 1 := by simp [pow]

theorem pow_add (x : ℂ) (a b : Exponent) (h : x ≠ 0 ∨ 0 ≤ a ∧ 0 ≤ b) :
    pow x (a + b) = pow x a * pow x b := by
  rcases h with h | ⟨ha,hb⟩
  · simpa [pow] using Complex.cpow_add (a : ℂ) (b : ℂ) h
  · rcases ha.eq_or_lt with rfl | ha
    · simp
    rcases hb.eq_or_lt with rfl | hb
    · simp
    exact (by simpa [pow] using (mergePositive x (a : ℂ) (b : ℂ)
      (by exact_mod_cast ha) (by exact_mod_cast hb)).symm)

theorem nonnegative_product {xs : List ℂ} (hx : ∀ x ∈ xs, Nonnegative x) :
    Nonnegative xs.prod := by
  induction xs with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨u,hu,rfl⟩ := hx x (by simp)
    obtain ⟨v,hv,ev⟩ := ih (fun y hy => hx y (by simp [hy]))
    exact ⟨u * v,mul_nonneg hu hv,by simp [ev]⟩

theorem pow_product (xs : List ℂ) (p : Exponent)
    (h : (∃ z : ℤ, p = z) ∨ ∀ x ∈ xs, Nonnegative x) :
    pow xs.prod p = (xs.map (fun x => pow x p)).prod := by
  rcases h with ⟨z,rfl⟩ | hs
  · simp only [pow,Rat.cast_intCast,Complex.cpow_intCast]
    exact List.prod_zpow
  · induction xs with
    | nil => simp [pow]
    | cons x xs ih =>
      have rest : ∀ y ∈ xs, Nonnegative y := fun y hy => hs y (by simp [hy])
      obtain ⟨a,ha,ea⟩ := hs x (by simp)
      obtain ⟨b,hb,eb⟩ := nonnegative_product rest
      simp only [List.prod_cons,List.map_cons,← ih rest]
      rw [← ea,← eb]
      exact Complex.mul_cpow_ofReal_nonneg ha hb (p : ℂ)

theorem pow_tower (x : ℂ) (a b : Exponent)
    (h : (∃ z : ℤ, b = z) ∨ Nonnegative x) : pow (pow x a) b = pow x (a * b) := by
  rcases h with ⟨z,rfl⟩ | ⟨r,hr,rfl⟩
  · simpa [pow] using (Complex.cpow_mul_int x (a : ℂ) z).symm
  · unfold pow
    rw [Rat.cast_mul, ← Complex.ofReal_ratCast a, Complex.cpow_mul_ofReal_nonneg hr,
      Complex.ofReal_cpow hr]

end Verin.Verified.Checking.Units
