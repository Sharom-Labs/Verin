module

public import Cedar.Rules.RootIsolation

/-! Counterexamples for root isolation: a sign change alone proves a root
    exists, never that it is the only one; `isolatedRoot` needs the count
    bound as well. -/
public section
namespace Cedar.MustFail
open Polynomial

/-- `x³ - x` changes sign on `(-2, 2)` but has the three roots `-1, 0, 1`
    there: a sign change does not isolate a root. -/
theorem signChangeNotIsolating : ¬ ∀ (p : ℝ[X]) (a b : ℝ), a ≤ b →
    p.eval a * p.eval b < 0 → ∃! x, x ∈ Set.Ioo a b ∧ p.eval x = 0 := by
  intro h
  obtain ⟨x, _, unique⟩ := h (X ^ 3 - X) (-2) 2 (by norm_num) (by simp; norm_num)
  have zero := unique 0 ⟨by norm_num, by simp⟩
  have one := unique 1 ⟨by norm_num, by simp⟩
  have : (0 : ℝ) = 1 := zero.trans one.symm
  norm_num at this

end Cedar.MustFail
