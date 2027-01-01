module
public import Verin.Rules.LambertW
public import Verin.Rules.Piecewise

@[expose] public section
namespace Verin.Rules
open Real Set

/-- A real inverse on one of the two monotone intervals. Its domain is
    the image of that interval, not all real arguments. -/
noncomputable def lambertInverse (s : Set ℝ) (z : ℝ) : Option ℝ := open Classical in
  if h : ∃ w ∈ s, lambertForward w = z then some h.choose else none

/-- The real charts of Lambert W. Other integer indices have no real chart
    here; this does not assert anything about their complex branches off zero. -/
noncomputable def realLambertWValue (k : ℤ) (z : ℝ) : Option ℝ :=
  if k = 0 then lambertInverse (Ici (-1)) z
  else if k = -1 then lambertInverse (Iic (-1)) z else none

private theorem lambertInverse_at {s : Set ℝ} (hinj : InjOn lambertForward s)
    {w : ℝ} (hw : w ∈ s) : lambertInverse s (lambertForward w) = some w := by
  classical
  unfold lambertInverse
  rw [dite_eq_left ⟨w,hw,rfl⟩]
  congr 1
  exact hinj (Exists.choose_spec (⟨w,hw,rfl⟩ : ∃ u ∈ s, lambertForward u = lambertForward w)).1
    hw (Exists.choose_spec (⟨w,hw,rfl⟩ : ∃ u ∈ s, lambertForward u = lambertForward w)).2

private theorem lower_at_zero : lambertInverse (Iic (-1)) 0 = none := by
  unfold lambertInverse
  apply dite_eq_right
  rintro ⟨w,hw,hz⟩
  have hh : w = 0 := (mul_eq_zero.mp hz).resolve_right (exp_ne_zero _)
  norm_num [hh] at hw

theorem lambertWAtZero (k : Option ℤ) :
    k.bind (fun n => realLambertWValue n 0) = k.bind (fun n => guardValue (n = 0) (some 0)) := by
  cases k with
  | none => rfl
  | some n =>
    by_cases h : n = 0
    · have h0 := lambertInverse_at lambertPrincipalBracket.injOn (w := 0) (by norm_num)
      simpa [realLambertWValue, h, guardValue, lambertForward] using h0
    · by_cases hn : n = -1 <;> simp [realLambertWValue, h, hn, guardValue, lower_at_zero]

theorem lambertWAtMinusOneOverE (k : Option ℤ) (h : ∀ n ∈ k, n = 0 ∨ n = -1) :
    k.bind (fun n => realLambertWValue n (-(exp (-1)))) = k.map (fun _ => -1) := by
  cases k with
  | none => rfl
  | some n =>
    rcases h n (by simp) with hn | hn
    · have hh := lambertInverse_at lambertPrincipalBracket.injOn (w := -1) (by simp)
      simpa [realLambertWValue, hn, lambertForward] using hh
    · have hh := lambertInverse_at lambertLowerBracket.injOn (w := -1) (by simp)
      simpa [realLambertWValue, hn, lambertForward] using hh

theorem lambertWAtE : realLambertWValue 0 (exp 1) = some 1 := by
  have h := lambertInverse_at lambertPrincipalBracket.injOn (w := 1) (by norm_num)
  simpa [realLambertWValue, lambertForward] using h

/-- At a positive argument the principal value is positive. -/
theorem lambertWPositive (z : ℝ) (hz : 0 < z) :
    ∃ r : ℝ, realLambertWValue 0 z = some r ∧ 0 < r := by
  have start : lambertForward 0 = 0 := zero_mul _
  have reach : z ≤ lambertForward z := le_mul_of_one_le_right hz.le (one_le_exp hz.le)
  obtain ⟨w, hw, e⟩ := intermediate_value_Icc hz.le
    (continuous_id.mul Real.continuous_exp : Continuous lambertForward).continuousOn
    ⟨start.le.trans hz.le, reach⟩
  have value : lambertForward w = z := e
  have positive : 0 < w := by
    refine hw.1.lt_of_ne fun h => hz.ne ?_
    rw [← value, ← h, start]
  have inside : w ∈ Ici (-1 : ℝ) := neg_one_lt_zero.le.trans positive.le
  refine ⟨w, ?_, positive⟩
  rw [← value, realLambertWValue, ite_eq_left rfl]
  exact lambertInverse_at lambertPrincipalBracket.injOn inside

end Verin.Rules
