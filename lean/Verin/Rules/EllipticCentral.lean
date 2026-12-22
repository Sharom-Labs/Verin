/- The central-strip argument is adapted from OSR-Lean (MIT). -/
module
public import Verin.GammaSegment
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section
namespace Verin.EllipticCentral
open Complex Set Verin.GammaBranch

noncomputable def root (z : ℂ) : ℂ := z ^ (2⁻¹ : ℂ)

noncomputable def amplitude (h : ℂ → ℂ) (φ : ℂ) : ℂ :=
  primitive (fun w => h (w ^ 2) * (root (1 - w ^ 2))⁻¹) (Complex.sin φ)

private theorem cos_re_pos {φ : ℂ} (h : |φ.re| < Real.pi / 2) :
    0 < (Complex.cos φ).re := by
  rw [Complex.cos_eq φ]
  have he : (Complex.cos φ.re * Complex.cosh φ.im - Complex.sin φ.re * Complex.sinh φ.im * I).re =
      Real.cos φ.re * Real.cosh φ.im := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp [Complex.mul_re, Complex.cos_ofReal_re]
  rw [he]
  exact mul_pos (Real.cos_pos_of_mem_Ioo (abs_lt.1 h)) (Real.cosh_pos _)

private theorem sq_mem_slit {z : ℂ} (h : 0 < z.re) : z ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hi : z.im = 0
  · left; simp [pow_two, hi]; exact h.ne'
  · right
    simp only [pow_two, Complex.mul_im]
    intro hc
    have hh : z.re * z.im = 0 := by linarith
    exact (mul_ne_zero h.ne' hi) hh

/-- The branch defined in the central strip by integrating in `w = sin φ`. -/
private theorem hasDerivAt_amplitude {R : Set ℂ} {h : ℂ → ℂ} (hR : IsOpen R)
    (hd : DifferentiableOn ℂ h R)
    (hr : ∀ s ∈ R, ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * s ∈ R)
    {φ : ℂ} (hφ : |φ.re| < Real.pi / 2) (hs : Complex.sin φ ^ 2 ∈ R) :
    HasDerivAt (amplitude h) (h (Complex.sin φ ^ 2)) φ := by
  have hc := cos_re_pos hφ
  have hcs : 1 - Complex.sin φ ^ 2 = Complex.cos φ ^ 2 := by
    linear_combination -Complex.sin_sq_add_cos_sq φ
  set U : Set ℂ := {w | 1 - w ^ 2 ∈ Complex.slitPlane ∧ w ^ 2 ∈ R}
  have hopen : IsOpen U := (Complex.isOpen_slitPlane.preimage (by fun_prop)).inter
    (hR.preimage (by fun_prop))
  have hf : DifferentiableOn ℂ (fun w => h (w ^ 2) * (root (1 - w ^ 2))⁻¹) U := by
    rintro w ⟨h1, h2⟩
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.mul ?_ ?_)
    · exact DifferentiableAt.comp (g := h) (f := fun w => w ^ 2) w
        (hd.differentiableAt (hR.mem_nhds h2)) (by fun_prop)
    · refine DifferentiableAt.fun_inv (DifferentiableAt.cpow_const (f := fun w => 1 - w ^ 2)
        (by fun_prop) h1) ?_
      simp [root, Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero h1]
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * Complex.sin φ ∈ U := by
    intro t ht
    have ht2 : t ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg t, pow_le_one₀ ht.1 ht.2⟩
    constructor
    · have hy : 1 - Complex.sin φ ^ 2 ∈ Complex.slitPlane := hcs ▸ sq_mem_slit hc
      have hh := Complex.starConvex_one_slitPlane.add_smul_sub_mem hy ht2.1 ht2.2
      convert hh using 1
      simp [Complex.real_smul]; ring
    · have hh := hr _ hs _ ht2
      rw [mul_pow]
      exact_mod_cast hh
  have hp := (hasDerivAt_primitive_of_segment hopen hf hseg).comp φ (Complex.hasDerivAt_sin φ)
  refine hp.congr_deriv ?_
  rw [hcs, root, Complex.sq_cpow_two_inv hc, mul_assoc,
    inv_mul_cancel₀ (fun h0 => by simp [h0] at hc), mul_one]

private def plane (m : ℂ) : Set ℂ := {s | 1 - m * s ∈ Complex.slitPlane}

private theorem plane_open (m : ℂ) : IsOpen (plane m) :=
  Complex.isOpen_slitPlane.preimage (by fun_prop)

private theorem plane_radial {m : ℂ} (s : ℂ) (hs : s ∈ plane m)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) * s ∈ plane m := by
  have hy : 1 - m * s ∈ Complex.slitPlane := hs
  have hh := Complex.starConvex_one_slitPlane.add_smul_sub_mem hy ht.1 ht.2
  change 1 - m * ((t : ℂ) * s) ∈ Complex.slitPlane
  convert hh using 1
  simp [Complex.real_smul]; ring

private theorem root_diff (m : ℂ) : DifferentiableOn ℂ (fun s => root (1 - m * s)) (plane m) :=
  fun s hs => (DifferentiableAt.cpow_const (f := fun s => 1 - m * s) (by fun_prop)
    hs).differentiableWithinAt

noncomputable def first (φ m : ℂ) : ℂ := amplitude (fun s => (root (1 - m * s))⁻¹) φ
noncomputable def second (φ m : ℂ) : ℂ := amplitude (fun s => root (1 - m * s)) φ
noncomputable def third (φ n m : ℂ) : ℂ :=
  amplitude (fun s => ((1 - n * s) * root (1 - m * s))⁻¹) φ

end Verin.EllipticCentral

namespace Verin.Rules
open Complex Verin.EllipticCentral
variable {f : ℂ → ℂ} {z df m : ℂ}

theorem derivativeEllipticFirstKindAmplitude (h : HasDerivAt f df z)
    (hφ : |(f z).re| < Real.pi / 2) (hs : 1 - m * Complex.sin (f z) ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun t => first (f t) m) ((root (1 - m * Complex.sin (f z) ^ 2))⁻¹ * df) z := by
  have hn : ∀ s ∈ plane m, root (1 - m * s) ≠ 0 := fun s hs => by
    simp [root, Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero hs]
  exact (hasDerivAt_amplitude (plane_open m) ((root_diff m).fun_inv hn) plane_radial hφ hs).comp z h

theorem derivativeEllipticSecondKindAmplitude (h : HasDerivAt f df z)
    (hφ : |(f z).re| < Real.pi / 2) (hs : 1 - m * Complex.sin (f z) ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun t => second (f t) m) (root (1 - m * Complex.sin (f z) ^ 2) * df) z :=
  (hasDerivAt_amplitude (plane_open m) (root_diff m) plane_radial hφ hs).comp z h

theorem derivativeEllipticThirdKindAmplitude {n : ℂ} (h : HasDerivAt f df z)
    (hφ : |(f z).re| < Real.pi / 2)
    (hm : 1 - m * Complex.sin (f z) ^ 2 ∈ Complex.slitPlane)
    (hn : 1 - n * Complex.sin (f z) ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun t => third (f t) n m)
      (((1 - n * Complex.sin (f z) ^ 2) * root (1 - m * Complex.sin (f z) ^ 2))⁻¹ * df) z := by
  let D := plane m ∩ plane n
  have hD : IsOpen D := (plane_open m).inter (plane_open n)
  have hroot := (root_diff m).mono (show D ⊆ plane m from Set.inter_subset_left)
  have hd : DifferentiableOn ℂ (fun s => ((1 - n * s) * root (1 - m * s))⁻¹) D := by
    apply (DifferentiableOn.mul (by fun_prop) hroot).fun_inv
    rintro s ⟨hms, hns⟩
    refine mul_ne_zero (Complex.slitPlane_ne_zero hns) ?_
    simp [root, Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero hms]
  have hr : ∀ s ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * s ∈ D := by
    rintro s ⟨hms, hns⟩ t ht
    exact ⟨plane_radial s hms t ht, plane_radial s hns t ht⟩
  exact (hasDerivAt_amplitude hD hd hr hφ ⟨hm, hn⟩).comp z h

end Verin.Rules
