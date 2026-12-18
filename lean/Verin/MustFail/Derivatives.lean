module
public import Verin.Rules.InverseDerivatives
public import Mathlib.Analysis.Real.Pi.Bounds
public import Verin.Rules.ComponentDerivatives
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Abs

/-! Definedness of a formula does not imply differentiability. In particular,
a locally continuous branch of log is essential in the varying-power rule. -/
public section
namespace Verin.MustFail
open Verin.Rules Filter Topology
open Complex (I)


theorem derivativeAbsAtZero : ¬ HasDerivAt (fun t : ℝ => |t|) 0 0 :=
  fun h => not_differentiableAt_abs_zero h.differentiableAt

theorem derivativeArcsinAtOne : ¬ DifferentiableAt ℂ arcsin 1 := by
  intro h
  have d := (Complex.hasDerivAt_sin _).comp 1 h.hasDerivAt
  have e : arcsin 1 = (Real.pi:ℂ)/2 := by simpa using arcsinReal 1 (by norm_num) le_rfl
  rw [show Complex.sin ∘ arcsin = id by funext; exact sinArcsin _,e,Complex.cos_pi_div_two,zero_mul] at d
  exact zero_ne_one (d.unique (hasDerivAt_id _))

/-- The negative axis takes the upper value. The putative angle derivative
in a vertical direction is -1, impossible at a local maximum. -/
theorem derivativeAtan2AcrossCut : ¬ HasDerivAt (fun t : ℝ => Complex.arg ⟨-1,t⟩) (-1) 0 := by
  have h : IsLocalMax (fun t : ℝ => Complex.arg ⟨-1,t⟩) 0 := by
    apply Eventually.of_forall; intro t
    change Complex.arg ⟨-1,t⟩ ≤ Complex.arg ⟨-1,0⟩
    rw [Complex.arg_eq_pi_iff.mpr (show ((⟨-1,0⟩ : ℂ).re < 0 ∧ (⟨-1,0⟩ : ℂ).im = 0) from ⟨by exact neg_one_lt_zero,rfl⟩)]
    exact Complex.arg_le_pi _
  intro d; exact neg_ne_zero.mpr one_ne_zero (h.hasDerivAt_eq_zero d)

theorem derivativeLogAcrossCut : ¬ HasDerivAt Complex.log (-1) (-1) := by
  intro h
  have a : HasDerivAt (fun t : ℝ => (⟨-1,t⟩ : ℂ)) I 0 := by
    convert (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const I).const_add (-1)) using 1
    · funext t; apply Complex.ext <;> simp
    · simp
  have b := h.comp_of_eq 0 a (by exact Complex.ext (by simp) (by simp))
  apply derivativeAtan2AcrossCut
  simpa [Function.comp_def,Complex.log_im] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 b

/-- Even if the composite has a derivative, a varying exponent can expose
an otherwise invisible jump of log. The base approaches -1 from below on
both sides, while its principal log *at* zero has imaginary part +π. -/
theorem derivativePowerAcrossCut :
    ∃ b : ℝ → ℂ, b 0 = -1 ∧ HasDerivAt b 0 0 ∧
      HasDerivAt (fun t : ℝ => b t ^ (t:ℂ)) (-(Real.pi*I)) 0 ∧
      ¬ HasDerivAt (fun t : ℝ => b t ^ (t:ℂ)) (Complex.log (b 0)) 0 := by
  let l : ℝ → ℂ := fun t => ((t:ℂ)^2-Real.pi)*I
  let b := fun t => Complex.exp (l t)
  have l0 : l 0 = -(Real.pi*I) := by simp [l]
  have b0 : b 0 = -1 := by rw [show b 0 = Complex.exp (l 0) from rfl,l0,Complex.exp_neg_pi_mul_I]
  have dt := (hasDerivAt_id' (0:ℝ)).ofReal_comp
  have dl : HasDerivAt l 0 0 := by
    simpa [l,sq] using (((dt.mul dt).sub_const (Real.pi:ℂ)).mul_const I)
  have d : HasDerivAt (fun t : ℝ => b t ^ (t:ℂ)) (-(Real.pi*I)) 0 := by
    have e : HasDerivAt (fun t : ℝ => Complex.exp (l t*t)) (-(Real.pi*I)) 0 := by
      simpa [l0] using derivativeExp (dl.mul dt)
    apply e.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 1 by norm_num),lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with t hi lo
    by_cases z : t = 0
    · simp [z]
    have p : 1 < Real.pi := by linarith [Real.pi_gt_three]
    have im : (l t).im = t^2-Real.pi := by simp [l,sq]
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),Complex.log_exp (by rw [im]; nlinarith [sq_pos_of_ne_zero z]) (by rw [im]; nlinarith)]
  refine ⟨b,b0,by simpa [b] using derivativeExp dl,d,?_⟩
  intro h; have e := d.unique h; rw [b0,Complex.log_neg_one] at e
  have k := congrArg Complex.im e; simp at k; linarith [Real.pi_pos]
end Verin.MustFail
