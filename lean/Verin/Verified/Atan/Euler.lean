module
public import Verin.Verified.Trig.Atan
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Atan
open Enclosure Exp Real

open Finset
noncomputable def y (x : ℝ) := x^2/(1+x^2)
noncomputable def coeff : Nat → ℝ
  | 0 => 1
  | n+1 => coeff n * (2*n+2)/(2*n+3)
noncomputable def term (n : Nat) (x : ℝ) := coeff n * (x/(1+x^2)) * y x ^ n
noncomputable def partialSum (n : Nat) (x : ℝ) := ∑ i ∈ range n, term i x

theorem coeff_bounds (n : Nat) : 0 ≤ coeff n ∧ coeff n ≤ 1 := by
  induction n with
  | zero => simp [coeff]
  | succ n h =>
    rw [coeff]; constructor
    · have := h.1; positivity
    rw [div_le_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_right h.2 (by positivity : (0:ℝ) ≤ 2*n+2)]

theorem dy (x : ℝ) : HasDerivAt y (2*x/(1+x^2)^2) x := by
  have d := (hasDerivAt_id' x).pow 2
  convert d.div (d.const_add 1) (by simp; positivity) using 1
  · rfl
  · simp; ring

theorem xpower (n : Nat) (x : ℝ) : HasDerivAt (fun t => t*y t^n)
    (y x^n * (1+2*n/(1+x^2))) x := by
  convert (hasDerivAt_id' x).mul ((dy x).pow n) using 1
  simp only [Pi.pow_apply]; cases n with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel,pow_succ (y x)]; unfold y; field_simp

theorem dt (n : Nat) (x : ℝ) : HasDerivAt (term n)
    (coeff n*y x^n/(1+x^2)*((2*n+1)-(2*n+2)*y x)) x := by
  have d := ((hasDerivAt_id' x).pow 2).const_add 1
  convert ((xpower n x).div d (by simp; positivity)).const_mul (coeff n) using 1
  · funext t; simp [term]; ring
  · simp; unfold y; field_simp; ring

theorem residual (n : Nat) (x : ℝ) : HasDerivAt (fun t => arctan t - partialSum n t)
    (coeff n*(2*n+1)*y x^n/(1+x^2)) x := by
  induction n with
  | zero => simpa [coeff,partialSum] using hasDerivAt_arctan x
  | succ n ih =>
    convert ih.sub (dt n x) using 1
    · funext t; simp [partialSum,sum_range_succ,sub_sub]
    · rw [coeff,pow_succ]; push_cast; field_simp; ring

theorem increasing {f d : ℝ → ℝ} (h : ∀ x, HasDerivAt f (d x) x) (p : ∀ x, 0 ≤ d x)
    {x : ℝ} (hx : 0 ≤ x) : f 0 ≤ f x := by
  apply monotone_of_deriv_nonneg (f := f) (fun t => (h t).differentiableAt) _ hx
  intro t; rw [(h t).deriv]; exact p t

/-- Compare the derivative of the finite remainder with that of x y^n. -/
theorem tail {x : ℝ} (hx : 0 ≤ x) (lx : x ≤ 1) (n : Nat) :
    |partialSum n x - arctan x| ≤ y x^n := by
  have z : partialSum n 0 = 0 := by simp [partialSum,term]
  have l := increasing (residual n) (by intro t; have := (coeff_bounds n).1; unfold y; positivity) hx
  have u := increasing (fun t => (xpower n t).sub (residual n t)) (by
    intro t; have yn : 0 ≤ y t^n := by unfold y; positivity
    rw [sub_nonneg]; field_simp
    nlinarith [mul_le_mul_of_nonneg_right (coeff_bounds n).2 (by positivity : (0:ℝ) ≤ (2*n+1)*y t^n),
      mul_nonneg yn (sq_nonneg t)]) hx
  simp only [Pi.sub_apply,z,arctan_zero,zero_mul,sub_zero] at l u
  rw [abs_sub_comm,abs_of_nonneg l]; exact (sub_nonneg.mp u).trans (mul_le_of_le_one_left (by unfold y; positivity) lx)
end Verin.Verified.Atan
