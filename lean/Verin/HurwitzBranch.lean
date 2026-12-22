/- Adapted from OSR-Lean, MIT License; see Verin/GammaBranch.LICENSE.md. -/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Verin.GammaSegment

@[expose] public section

/-!
# The Hurwitz zeta function `ζ(s, a)` for `Re a > 0`

For `Re s > 1` it is `Σ (n + a)^(-s)`.  The value for every other `s ≠ 1` comes from
`∂ζ(s, a)/∂a = -s ζ(s + 1, a)` and `ζ(s, 1) = ζ(s)`, Mathlib's Riemann zeta function:

  `ζ(s, a) = ζ(s) - s ∫₁ᵃ ζ(s + 1, t) dt`,

used as often as needed to reach `Re s > 1`; it starts from `ζ(0, a) = 1/2 - a` if `s` is an integer
`≤ 0`.  `hasDerivAt_hurwitz` is the derivative in `a`.
-/

namespace Verin.HurwitzBranch

open Complex Filter Topology Set Verin.GammaBranch

theorem isOpen_re_pos (δ : ℝ) : IsOpen {a : ℂ | δ < a.re} := isOpen_lt continuous_const continuous_re

theorem preconnected_re_pos (δ : ℝ) : IsPreconnected {a : ℂ | δ < a.re} :=
  (convex_halfSpace_re_gt δ).isPreconnected

theorem natCast_add_ne_zero {a : ℂ} (ha : 0 < a.re) (n : ℕ) : (n : ℂ) + a ≠ 0 := fun h => by
  have := congrArg re h
  simp only [add_re, natCast_re, zero_re] at this
  linarith [n.cast_nonneg (α := ℝ)]

/-- The terms of the series, uniformly for `Re a > δ`. -/
theorem norm_natCast_add_cpow_le {a : ℂ} {δ : ℝ} (hδ : 0 < δ) (ha : δ < a.re) {s : ℂ}
    (hs : 0 < s.re) (n : ℕ) :
    ‖((n : ℂ) + a) ^ (-s)‖ ≤ Real.exp (Real.pi * |s.im|) * (1 / |(n : ℝ) + δ| ^ s.re) := by
  have h0 := natCast_add_ne_zero (hδ.trans ha) n
  have hp : 0 < (n : ℝ) + δ := by positivity
  have h1 : (n : ℝ) + δ ≤ ‖(n : ℂ) + a‖ :=
    le_trans (by simp only [add_re, natCast_re]; linarith) (re_le_norm ((n : ℂ) + a))
  rw [norm_cpow_of_ne_zero h0, neg_re, neg_im, div_eq_mul_inv, ← Real.exp_neg, abs_of_pos hp,
    mul_comm, one_div, ← Real.rpow_neg hp.le]
  refine mul_le_mul (Real.exp_le_exp.2 ?_)
    (Real.rpow_le_rpow_of_nonpos hp h1 (by linarith)) (by positivity) (by positivity)
  calc -(arg (n + a) * -s.im) ≤ |arg (n + a) * s.im| := by
        rw [mul_neg, neg_neg]; exact le_abs_self _
    _ ≤ Real.pi * |s.im| := by
        rw [abs_mul]; gcongr; exact abs_arg_le_pi _

theorem summable_natCast_add_bound {δ : ℝ} {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ => Real.exp (Real.pi * |s.im|) * (1 / |(n : ℝ) + δ| ^ s.re) :=
  ((Real.summable_one_div_nat_add_rpow δ s.re).2 hs).mul_left _

/-- `Σ (n + a)^(-s)`. -/
noncomputable def hurwitzSeries (s a : ℂ) : ℂ := ∑' n : ℕ, ((n : ℂ) + a) ^ (-s)

theorem hasDerivAt_hurwitzSeries {s a : ℂ} (hs : 1 < s.re) (ha : 0 < a.re) :
    HasDerivAt (hurwitzSeries s) (-s * hurwitzSeries (s + 1) a) a := by
  have hδ : 0 < a.re / 2 := by linarith
  have hs1 : 1 < (s + 1).re := by simp only [add_re, one_re]; linarith
  have h0 : ∀ n : ℕ, ‖((n : ℂ) + a) ^ (-s)‖ ≤ _ :=
    norm_natCast_add_cpow_le hδ (by linarith) (by linarith)
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) y => ((n : ℂ) + y) ^ (-s))
    (g' := fun (n : ℕ) y => -s * ((n : ℂ) + y) ^ (-(s + 1)))
    ((summable_natCast_add_bound (δ := a.re / 2) hs1).mul_left ‖-s‖)
    (isOpen_re_pos (a.re / 2)) (preconnected_re_pos _) (fun n y hy => ?_) (fun n y hy => ?_)
    (y₀ := a) (by simp only [mem_ofPred_eq]; linarith)
    (.of_norm_bounded (summable_natCast_add_bound (δ := a.re / 2) hs) h0)
    (y := a) (by simp only [mem_ofPred_eq]; linarith)
  · rw [hurwitzSeries, ← tsum_mul_left]
    exact h
  · have hy' : 0 < y.re := hδ.trans hy
    have h2 : (n : ℂ) + y ∈ slitPlane := .inl (by
      simp only [add_re, natCast_re]; positivity)
    refine (((hasDerivAt_id y).const_add (n : ℂ)).cpow_const (c := -s) h2).congr_deriv ?_
    rw [mul_one, show -s - 1 = -(s + 1) by ring]
    rfl
  · rw [norm_mul]
    gcongr
    exact norm_natCast_add_cpow_le hδ hy (by linarith) n

theorem hurwitzSeries_one {s : ℂ} (hs : 1 < s.re) : hurwitzSeries s 1 = riemannZeta s := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, hurwitzSeries]
  simp [cpow_neg]

/-- `k` steps of the recursion. -/
noncomputable def hurwitzStep : ℕ → ℂ → ℂ → ℂ
  | 0, s, a => hurwitzSeries s a
  | k + 1, s, a => if s = 0 then 1 / 2 - a
      else riemannZeta s - s * primitive (fun w => hurwitzStep k (s + 1) (1 + w)) (a - 1)

/-- The number of steps to `Re s > 1`. -/
noncomputable def hurwitzDepth (s : ℂ) : ℕ := ⌊2 - s.re⌋₊

theorem one_lt_re_of_depth {s : ℂ} (h : hurwitzDepth s = 0) : 1 < s.re := by
  have := Nat.floor_eq_zero.1 h
  linarith

theorem hurwitzDepth_eq_zero {s : ℂ} (h : 1 < s.re) : hurwitzDepth s = 0 :=
  Nat.floor_eq_zero.2 (by linarith)

theorem hurwitzDepth_add_one {s : ℂ} {k : ℕ} (h : hurwitzDepth s = k + 1) :
    hurwitzDepth (s + 1) = k := by
  rw [hurwitzDepth, show 2 - (s + 1).re = 2 - s.re - 1 by simp only [add_re, one_re]; ring,
    Nat.floor_sub_one]
  exact Nat.sub_eq_of_eq_add h

/-- The Hurwitz zeta function `ζ(s, a)`, for `s ≠ 1` and `Re a > 0`. -/
noncomputable def hurwitz (s a : ℂ) : ℂ := hurwitzStep (hurwitzDepth s) s a

/-- The integral along the segment from `1` of a function holomorphic for `Re > 0`. -/
theorem hasDerivAt_primitive_one_re {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {a | 0 < a.re}) {z : ℂ}
    (hz : 0 < z.re) : HasDerivAt (fun v => primitive (fun w => f (1 + w)) (v - 1)) (f z) z := by
  have h1 := hasDerivAt_primitive_of_segment (f := fun w => f (1 + w)) (z := z - 1)
    ((isOpen_re_pos 0).preimage (by fun_prop : Continuous fun w : ℂ => 1 + w))
    (hf.comp (by fun_prop) fun w hw => hw) fun t ht => by
      simp only [mem_preimage, mem_ofPred_eq, add_re, one_re, re_ofReal_mul, sub_re]
      rcases ht.1.eq_or_lt with h | h
      · rw [← h]; norm_num
      · nlinarith [mul_pos h hz, ht.2]
  have h2 := h1.comp z ((hasDerivAt_id z).sub_const 1)
  rw [add_sub_cancel, mul_one] at h2
  exact h2

/-- `∂ζ(s, a)/∂a = -s ζ(s + 1, a)`, for `s ≠ 0, 1`. -/
theorem hasDerivAt_hurwitz {s a : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (ha : 0 < a.re) :
    HasDerivAt (hurwitz s) (-s * hurwitz (s + 1) a) a := by
  suffices H : ∀ k : ℕ, ∀ s : ℂ, s ≠ 1 → hurwitzDepth s = k → ∀ a : ℂ, 0 < a.re →
      DifferentiableAt ℂ (hurwitzStep k s) a ∧
        (s ≠ 0 → HasDerivAt (hurwitzStep k s) (-s * hurwitz (s + 1) a) a) from
    (H _ s h1 rfl a ha).2 h0
  clear h0 h1 ha s a
  intro k
  induction k with
  | zero =>
    intro s _ hk a ha
    have hs := one_lt_re_of_depth hk
    have h := hasDerivAt_hurwitzSeries hs ha
    refine ⟨h.differentiableAt, fun _ => ?_⟩
    rw [hurwitz, hurwitzDepth_eq_zero (by simp only [add_re, one_re]; linarith)]
    exact h
  | succ k ih =>
    intro s h1 hk a ha
    by_cases h0 : s = 0
    · subst h0
      refine ⟨?_, fun h => absurd rfl h⟩
      have : hurwitzStep (k + 1) 0 = fun a => 1 / 2 - a := by funext a; simp [hurwitzStep]
      rw [this]
      fun_prop
    have hd := hurwitzDepth_add_one hk
    have hf : DifferentiableOn ℂ (hurwitzStep k (s + 1)) {a | 0 < a.re} := fun b hb =>
      (ih (s + 1) (by simpa using h0) hd b hb).1.differentiableWithinAt
    have h := ((hasDerivAt_primitive_one_re hf ha).const_mul s).const_sub (riemannZeta s)
    have he : hurwitzStep (k + 1) s = fun a => riemannZeta s -
        s * primitive (fun w => hurwitzStep k (s + 1) (1 + w)) (a - 1) := by
      funext a; simp [hurwitzStep, h0]
    rw [he, hurwitz, hd]
    exact ⟨h.differentiableAt, fun _ => h.congr_deriv (by ring)⟩

/-- `ζ(s, 1) = ζ(s)`. -/
theorem hurwitz_one {s : ℂ} (h1 : s ≠ 1) : hurwitz s 1 = riemannZeta s := by
  rw [hurwitz]
  rcases hk : hurwitzDepth s with _ | k
  · exact hurwitzSeries_one (one_lt_re_of_depth hk)
  · by_cases h0 : s = 0
    · subst h0; rw [hurwitzStep, riemannZeta_zero]; norm_num
    · simp [hurwitzStep, h0, primitive]


end Verin.HurwitzBranch
