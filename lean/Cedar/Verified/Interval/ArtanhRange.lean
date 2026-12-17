module
public import Cedar.Verified.Interval.ArtanhPoint
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Interval
open Enclosure Exp Real

def Region (i : Bool) (m r : ℝ) := if i then |m|+r < 1 else 1 < |m|-r

theorem region {i m r x} (h : Region i m r) (mem : |x-m| ≤ r) :
    |x| ≠ 1 ∧ (if i then 0 ≤ 1-x^2 else 1-x^2 ≤ 0) := by
  cases i <;> simp [Region] at h ⊢
  · have l : 1 < |x| := by linarith [abs_sub_abs_le_abs_sub m x,abs_sub_comm x m]
    exact ⟨l.ne',by nlinarith [sq_abs x]⟩
  · have l : |x| < 1 := by linarith [abs_sub_abs_le_abs_sub x m]
    exact ⟨l.ne,by nlinarith [sq_abs x,abs_nonneg x]⟩

theorem partOrder {i m r x y} (h : Region i m r) (hx : m-r ≤ x) (hy : y ≤ m+r) (le : x ≤ y) :
    if i then part x ≤ part y else part y ≤ part x := by
  rcases le.eq_or_lt with e|e
  · simp [e]
  have d (t : ℝ) (ht : t ∈ Set.Icc x y) := partDeriv (region h (x := t) (abs_le.mpr (by constructor <;> linarith [ht.1,ht.2]))).1
  obtain ⟨t,ht,et⟩ := exists_hasDerivAt_eq_slope part (fun t => 1/(1-t^2)) e
    (fun t ht => (d t ht).continuousAt.continuousWithinAt) (fun t ht => d t (Set.Ioo_subset_Icc_self ht))
  have a := (region h (x := t) (abs_le.mpr (by constructor <;> linarith [ht.1,ht.2]))).2
  rw [eq_div_iff (by linarith : y-x ≠ 0)] at et
  cases i <;> simp only [ite_true,Bool.false_eq_true,ite_false] at a ⊢
  · linarith [mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos zero_le_one a) (sub_nonneg.mpr le)]
  · linarith [mul_nonneg (div_nonneg zero_le_one a) (sub_nonneg.mpr le)]

theorem partSlope {i m r x d} (h : Region i m r) (mem : |x-m| ≤ r) (p : 0 < d)
    (bound : d ≤ if i then 1-(|m|+r)^2 else (|m|-r)^2-1) : |part x-part m| ≤ r/d := by
  rw [div_eq_mul_inv]; apply slope (g := fun t => 1/(1-t^2)) mem (by positivity)
  intro t ht; refine ⟨partDeriv (region h ht).1,?_⟩
  rw [one_div,abs_inv]; apply inv_anti₀ p; apply bound.trans
  cases i <;> simp [Region] at h ⊢
  · have l : |m|-r ≤ |t| := by linarith [abs_sub_abs_le_abs_sub m t,abs_sub_comm t m]
    nlinarith [sq_abs t,neg_le_abs (1-t^2)]
  · have l : |t| ≤ |m|+r := by linarith [abs_sub_abs_le_abs_sub t m]
    nlinarith [sq_abs t,abs_nonneg t,le_abs_self (1-t^2)]
end Cedar.Verified.Interval
