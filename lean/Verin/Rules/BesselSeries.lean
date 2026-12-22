module
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section
namespace Verin.Rules
open Complex Filter Set FormalMultilinearSeries
open scoped Real Topology

noncomputable abbrev regularized01 (a : ℂ) := regularizedHGFun 0 {a}

private noncomputable abbrev coef (a : ℂ) := regularizedHGFunCoeff 0 {a}

private theorem coefficientShift (a : ℂ) (n : ℕ) :
    (n + 1 : ℂ) * coef a (n + 1) = coef (a + 1) n := by
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton, Nat.factorial_succ,
    Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_assoc]
  rw [show a + (↑n + 1) = a + (1 + ↑n) by ring, mul_assoc, ← mul_div_assoc,
      mul_div_mul_left _ _ hn]

private theorem series_eq (a z : ℂ) : regularized01 a z = ∑' n : ℕ, coef a n * z ^ n := by
  simp [regularizedHGFun, FormalMultilinearSeries.sum, mul_comm]

private theorem derivativeTerm (a z : ℂ) (n : ℕ) :
    coef a (n + 1) * (((n + 1 : ℕ) : ℂ) * z ^ ((n + 1 : ℕ) - 1)) =
      z ^ n * coef (a + 1) n := by
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  calc
    _ = z ^ n * ((n + 1 : ℂ) * coef a (n + 1)) := by ring
    _ = _ := by rw [coefficientShift]

theorem derivativeRegularized01 (a z : ℂ) : HasDerivAt (regularized01 a) (regularized01 (a + 1) z) z := by
  let r := ‖z‖ + 1
  let u (n : ℕ) := ‖coef a n * ((n : ℂ) * (r : ℂ) ^ (n - 1))‖
  have hr : 0 < r := by dsimp [r]; positivity
  have hu : Summable u := by
    apply (summable_nat_add_iff 1).1
    have h := (summable_pow_mul_regularizedHGFunCoeff_zero (b := {(a + 1)}) (r : ℂ)).norm
    convert h using 1
    funext n
    exact congrArg norm (derivativeTerm a (r : ℂ) n)
  have h0 := summable_pow_mul_regularizedHGFunCoeff_zero (b := {a}) (0 : ℂ)
  have h := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    (fun n t _ => (hasDerivAt_pow n t).const_mul (coef a n))
    (t := Metric.ball (0 : ℂ) r) (y₀ := (0 : ℂ)) (y := z)
    (by
      intro n t ht
      have ht' : ‖t‖ ≤ r := by simpa [Metric.mem_ball, dist_zero_right] using (le_of_lt (Metric.mem_ball.mp ht))
      simp only [u, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
      gcongr)
    (Metric.mem_ball_self hr)
    (by simpa [mul_comm] using h0)
    (by simp [r, Metric.mem_ball, dist_zero_right])
  have hsum : Summable (fun n : ℕ => coef a n * ((n : ℂ) * z ^ (n - 1))) := by
    apply (summable_nat_add_iff 1).1
    simpa only [derivativeTerm] using (summable_pow_mul_regularizedHGFunCoeff_zero (b := {a + 1}) z)
  rw [hsum.tsum_eq_zero_add] at h
  have hpoint (t : ℂ) : (∑' n : ℕ, coef a n * t ^ n) = regularized01 a t := (series_eq a t).symm
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, derivativeTerm] at h
  rw [series_eq (a + 1) z, tsum_congr (fun n => mul_comm (coef (a + 1) n) (z ^ n))]
  exact h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun t => (hpoint t).symm))

noncomputable def cylindrical (s ν x : ℂ) := (x / 2) ^ ν * regularized01 (ν + 1) (s * (x / 2) ^ 2)

private theorem half_slope (x : ℂ) : HasDerivAt (fun t : ℂ => t / 2) (1 / 2) x :=
  (hasDerivAt_id x).div_const _

private theorem power_step {t ν : ℂ} (ht : t ≠ 0) : t ^ (ν - 1) * t = t ^ ν := by
  calc
    _ = t ^ (ν - 1) * t ^ (1 : ℂ) := by rw [Complex.cpow_one]
    _ = _ := by rw [← Complex.cpow_add _ _ ht]; simp

private theorem even_step {t ν : ℂ} (ht : t ≠ 0) : t ^ (ν - 1) * t ^ (2 : ℕ) = t ^ (ν + 1) := by
  rw [pow_two, ← mul_assoc, power_step ht]
  calc
    _ = t ^ ν * t ^ (1 : ℂ) := by rw [Complex.cpow_one]
    _ = _ := by rw [← Complex.cpow_add _ _ ht]

theorem derivativeCylindrical (s ν x : ℂ) (hx : x / 2 ∈ Complex.slitPlane) :
    HasDerivAt (cylindrical s ν)
      ((cylindrical s (ν - 1) x + s * cylindrical s (ν + 1) x) / 2) x := by
  have hne := Complex.slitPlane_ne_zero hx
  have hz : HasDerivAt (fun t : ℂ => s * (t / 2) ^ 2) (s * (x / 2)) x := by
    convert ((half_slope x).pow 2).const_mul s using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have h := ((half_slope x).cpow_const (c := ν) hx).mul
    ((derivativeRegularized01 (ν + 1) (s * (x / 2) ^ 2)).comp x hz)
  refine h.congr_deriv ?_
  dsimp [cylindrical, Function.comp_def]
  rw [show ν - 1 + 1 = ν by ring]
  have hrec : regularized01 ν (s * (x / 2)^2) =
      ν * regularized01 (ν + 1) (s * (x / 2)^2) +
      (s * (x / 2)^2) * regularized01 (ν + 2) (s * (x / 2)^2) :=
    regularizedHGFun_zero_singleton_eq_mul_add_mul ν _
  rw [hrec]
  rw [show ν + 2 = ν + 1 + 1 by ring]
  have hp := power_step (ν := ν) hne
  have hq := even_step (ν := ν) hne
  generalize x / 2 = t at *
  linear_combination (-(s * regularized01 (ν + 1 + 1) (s * t ^ 2) * t)) * hp +
    (s * regularized01 (ν + 1 + 1) (s * t ^ 2) / 2) * hq

noncomputable def modifiedBesselI (ν : ℂ) := cylindrical 1 ν

noncomputable def nonintegerBesselY (ν x : ℂ) :=
  (cos ((π : ℂ) * ν) * besselJ ν x - besselJ (-ν) x) / sin ((π : ℂ) * ν)

noncomputable def nonintegerBesselK (ν x : ℂ) :=
  ((π : ℂ) / 2) * (modifiedBesselI (-ν) x - modifiedBesselI ν x) / sin ((π : ℂ) * ν)

theorem derivativeBesselFirstKind (ν x : ℂ) (hx : x / 2 ∈ slitPlane) :
    HasDerivAt (besselJ ν) ((besselJ (ν - 1) x - besselJ (ν + 1) x) / 2) x := by
  have hc (w : ℂ) : cylindrical (-1) w = besselJ w := by
    funext t
    simp [cylindrical, besselJ, regularized01]
  simpa only [hc, neg_one_mul, ← sub_eq_add_neg] using derivativeCylindrical (-1) ν x hx

theorem derivativeModifiedBesselFirstKind (ν x : ℂ) (hx : x / 2 ∈ slitPlane) :
    HasDerivAt (modifiedBesselI ν)
      ((modifiedBesselI (ν - 1) x + modifiedBesselI (ν + 1) x) / 2) x := by
  simpa [modifiedBesselI] using derivativeCylindrical 1 ν x hx

private theorem sin_order_prev (ν : ℂ) : sin ((π : ℂ) * (ν - 1)) = -sin ((π : ℂ) * ν) := by
  rw [mul_sub, mul_one, sin_sub, sin_pi, cos_pi]
  ring

private theorem sin_order_next (ν : ℂ) : sin ((π : ℂ) * (ν + 1)) = -sin ((π : ℂ) * ν) := by
  rw [mul_add, mul_one, sin_add, sin_pi, cos_pi]
  ring

private theorem cos_order_prev (ν : ℂ) : cos ((π : ℂ) * (ν - 1)) = -cos ((π : ℂ) * ν) := by
  rw [mul_sub, mul_one, cos_sub, sin_pi, cos_pi]
  ring

private theorem cos_order_next (ν : ℂ) : cos ((π : ℂ) * (ν + 1)) = -cos ((π : ℂ) * ν) := by
  rw [mul_add, mul_one, cos_add, sin_pi, cos_pi]
  ring

theorem derivativeBesselSecondKind (ν x : ℂ) (hx : x / 2 ∈ slitPlane)
    (hn : sin ((π : ℂ) * ν) ≠ 0) : HasDerivAt (nonintegerBesselY ν)
      ((nonintegerBesselY (ν - 1) x - nonintegerBesselY (ν + 1) x) / 2) x := by
  have hp := (derivativeBesselFirstKind ν x hx).const_mul (cos ((π : ℂ) * ν))
  have hm := derivativeBesselFirstKind (-ν) x hx
  refine ((hp.sub hm).div_const _).congr_deriv ?_
  unfold nonintegerBesselY
  rw [cos_order_prev, cos_order_next, sin_order_prev, sin_order_next]
  rw [show -(ν - 1) = -ν + 1 by ring, show -(ν + 1) = -ν - 1 by ring]
  field_simp
  ring

theorem derivativeModifiedBesselSecondKind (ν x : ℂ) (hx : x / 2 ∈ slitPlane)
    (hn : sin ((π : ℂ) * ν) ≠ 0) : HasDerivAt (nonintegerBesselK ν)
      (-(nonintegerBesselK (ν - 1) x + nonintegerBesselK (ν + 1) x) / 2) x := by
  have hp := derivativeModifiedBesselFirstKind ν x hx
  have hm := derivativeModifiedBesselFirstKind (-ν) x hx
  refine (((hm.sub hp).const_mul ((π : ℂ) / 2)).div_const _).congr_deriv ?_
  unfold nonintegerBesselK
  rw [sin_order_prev, sin_order_next]
  rw [show -(ν - 1) = -ν + 1 by ring, show -(ν + 1) = -ν - 1 by ring]
  field_simp
  ring

private theorem extend_derivative {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f univ) (hg : AnalyticOnNhd ℂ g univ)
    (h : ∀ x : ℂ, x / 2 ∈ slitPlane → HasDerivAt f (g x) x) (x : ℂ) : HasDerivAt f (g x) x := by
  have ho : IsOpen {t : ℂ | t / 2 ∈ slitPlane} :=
    isOpen_slitPlane.preimage (by fun_prop)
  have h1 : (1 : ℂ) ∈ {t : ℂ | t / 2 ∈ slitPlane} := by
    change (1 : ℂ) / 2 ∈ slitPlane
    rw [mem_slitPlane_iff]
    left
    norm_num [div_re]
  have he : deriv f =ᶠ[𝓝 (1 : ℂ)] g := by
    filter_upwards [ho.mem_nhds h1] with t ht
    exact (h t ht).deriv
  have hg' := (hf.deriv_of_isOpen isOpen_univ).eq_of_eventuallyEq hg he
  rw [← hg']
  exact (hf x (mem_univ _)).differentiableAt.hasDerivAt

theorem derivativeBesselFirstKindInteger (ν : ℤ) (x : ℂ) :
    HasDerivAt (besselJ ν) ((besselJ (ν - 1) x - besselJ (ν + 1) x) / 2) x := by
  have hm := analyticOnNhd_besselJ_int (ν - 1)
  have hp := analyticOnNhd_besselJ_int (ν + 1)
  push_cast at hm hp
  exact extend_derivative (analyticOnNhd_besselJ_int ν) ((hm.sub hp).div_const (c := 2))
    (derivativeBesselFirstKind ν) x

private theorem modified_entire (ν : ℤ) : AnalyticOnNhd ℂ (modifiedBesselI ν) univ := by
  have he (x : ℂ) : modifiedBesselI ν x = (I ^ ν)⁻¹ * besselJ ν (I * x) := by
    unfold modifiedBesselI cylindrical besselJ
    simp only [cpow_intCast, one_mul, mul_div_assoc, mul_zpow, mul_pow, I_sq, neg_one_mul, neg_neg]
    have hn : (I : ℂ) ^ ν ≠ 0 := zpow_ne_zero _ I_ne_zero
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  intro x _
  rw [show modifiedBesselI ν = fun t => (I ^ ν)⁻¹ * besselJ ν (I * t) from funext he]
  fun_prop

theorem derivativeModifiedBesselFirstKindInteger (ν : ℤ) (x : ℂ) :
    HasDerivAt (modifiedBesselI ν) ((modifiedBesselI (ν - 1) x + modifiedBesselI (ν + 1) x) / 2) x := by
  have hm := modified_entire (ν - 1)
  have hp := modified_entire (ν + 1)
  push_cast at hm hp
  exact extend_derivative (modified_entire ν) ((hm.add hp).div_const (c := 2))
    (derivativeModifiedBesselFirstKind ν) x

end Verin.Rules
