module

public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Complex.Basic
public import Verin.Rules.SpecialValueOptions

public section
namespace Verin.Rules

/-- Including the factor 1 gives the product used for nonnegative literals. -/
theorem factorialValue (o : Option ℕ) :
    o.map Nat.factorial = o.map (fun n => ∏ j ∈ Finset.range n, (j + 1)) :=
  congrArg (fun f => o.map f) (funext Nat.factorial_eq_prod_range_add_one)

theorem factorialPositive (n : ℕ) : ∃ r : ℝ, (n.factorial : ℂ) = r ∧ 0 < r :=
  ⟨n.factorial, (Complex.ofReal_natCast _).symm, Nat.cast_pos.mpr n.factorial_pos⟩

private theorem factorialRatioValue (m k : ℕ) :
    ((m + k).factorial : ℚ) / (m.factorial : ℚ) = ((m + 1).ascFactorial k : ℚ) := by
  have hn : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero m)
  apply (div_eq_iff hn).mpr
  rw [mul_comm]
  exact_mod_cast (Nat.factorial_mul_ascFactorial m k).symm

/-- The numerator is the larger factorial. -/
theorem factorialRatio (lo gap : Option ℕ) :
    (specialPair lo gap).map (fun (m, k) => ((m + k).factorial : ℚ) / (m.factorial : ℚ)) =
      (specialPair lo gap).map (fun (m, k) => ((m + 1).ascFactorial k : ℚ)) :=
  congrArg (fun f => (specialPair lo gap).map f) (funext fun (m, k) => factorialRatioValue m k)

/-- The numerator is the smaller factorial. -/
theorem factorialRatioReciprocal (lo gap : Option ℕ) :
    (specialPair lo gap).map (fun (m, k) => (m.factorial : ℚ) / ((m + k).factorial : ℚ)) =
      (specialPair lo gap).map (fun (m, k) => ((m + 1).ascFactorial k : ℚ)⁻¹) := by
  apply congrArg (fun f => (specialPair lo gap).map f)
  funext ⟨m, k⟩
  dsimp only
  rw [← factorialRatioValue, inv_div]

end Verin.Rules
