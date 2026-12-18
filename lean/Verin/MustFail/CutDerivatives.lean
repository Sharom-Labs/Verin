module
public import Verin.MustFail.Derivatives
public import Verin.Rules.CutDerivatives
public import Verin.Rules.PiecewiseDerivatives

public section
namespace Verin.MustFail
open Verin.Rules Filter Topology
open Complex (I)

/-- At the cut the real part of a principal square root is a minimum.
A complex derivative would therefore vanish in both coordinate directions,
inconsistent with differentiating its square at a regular crossing. -/
private lemma rootCrossing {f : ℂ → ℂ} {x d : ℂ} (h : HasDerivAt f d x)
    (nd : d ≠ 0) (neg : (f x).re < 0) (real : (f x).im = 0) :
    ¬ DifferentiableAt ℂ (fun z => f z ^ (1/2:ℂ)) x := by
  let r := fun z => f z ^ (1/2:ℂ)
  have sq : r^2 = f := funext fun z => squareRootSquared _
  have zero : (r x).re = 0 := by
    have a := congrArg Complex.re (congrFun sq x)
    have b := congrArg Complex.im (congrFun sq x)
    simp only [Pi.pow_apply,pow_two,Complex.mul_re,Complex.mul_im,real] at a b
    by_contra ne
    have im : (r x).im = 0 := (mul_eq_zero.mp (show (r x).re*(r x).im = 0 by nlinarith)).resolve_left ne
    rw [im] at a; nlinarith
  intro hr
  have dr : HasDerivAt r (deriv r x) x := hr.hasDerivAt
  have van (v : ℂ) : (deriv r x * v).re = 0 := by
    have path := ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const v).const_add x
    have p := dr.comp_of_eq 0 path (by simp)
    have m : IsLocalMin (fun t : ℝ => (r (x+t*v)).re) 0 := by
      apply Eventually.of_forall; intro t
      change (r (x+(0:ℝ)*v)).re ≤ (r (x+t*v)).re
      simp only [Complex.ofReal_zero,zero_mul,add_zero,zero]; exact halfPowerRe _
    simpa using m.hasDerivAt_eq_zero (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 p)
  have z : deriv r x = 0 := Complex.ext (by simpa using van 1) (by simpa using van I)
  have a := dr.pow 2
  rw [sq,z,mul_zero] at a; exact nd (h.unique a)

theorem derivativeSqrtAcrossCut : ¬ DifferentiableAt ℂ (fun z : ℂ => z^(1/2:ℂ)) (-1) :=
  rootCrossing (hasDerivAt_id' _) one_ne_zero (by simp) (by simp)

theorem derivativeArcsinAcrossCut : ¬ DifferentiableAt ℂ arcsin 2 := by
  intro h
  have d := ((hasDerivAt_id' (2:ℂ)).pow 2).const_sub 1
  apply rootCrossing d (by norm_num) (by norm_num [pow_two]) (by norm_num [pow_two])
  exact ((Complex.hasDerivAt_cos _).differentiableAt.comp 2 h).congr_of_eventuallyEq
    (Eventually.of_forall fun z => (cosArcsinRoot z).symm)

theorem derivativeArccosAcrossCut : ¬ DifferentiableAt ℂ arccos 2 := by
  intro h; apply derivativeArcsinAcrossCut
  simpa [arccos,Function.comp_def] using h.const_sub ((Real.pi:ℂ)/2)

theorem derivativeArsinhAcrossCut : ¬ DifferentiableAt ℂ arsinh (2*I) := by
  intro h
  have d := ((hasDerivAt_id' (2*I)).pow 2).const_add 1
  apply rootCrossing d (by norm_num [Complex.I_ne_zero]) (by norm_num [mul_pow,Complex.I_sq])
    (by norm_num [mul_pow,Complex.I_sq])
  exact ((Complex.hasDerivAt_cosh _).differentiableAt.comp _ h).congr_of_eventuallyEq
    (Eventually.of_forall fun z => (coshArsinhRoot z).symm)

theorem derivativeArcoshAcrossCut : ¬ DifferentiableAt ℂ arcosh 0 := by
  intro h
  apply rootCrossing ((hasDerivAt_id' (0:ℂ)).sub_const 1) one_ne_zero (by simp) (by simp)
  have a : DifferentiableAt ℂ (fun z : ℂ => (z+1)^(1/2:ℂ)) 0 :=
    ((hasDerivAt_id' (0:ℂ)).add_const 1).differentiableAt.cpow_const (by simp [Complex.mem_slitPlane_iff])
  apply (((Complex.hasDerivAt_sinh _).differentiableAt.comp _ h).div a (by simp)).congr_of_eventuallyEq
  filter_upwards [(a.continuousAt.eventually_ne (show ((0:ℂ)+1)^(1/2:ℂ) ≠ 0 by simp))] with z hz
  simp only [Pi.div_apply,Function.comp_apply,sinhArcoshRoot,mul_div_cancel_left₀ _ hz]

/-- Along either inverse tangent's affine input the singular logarithm
can be recovered from the output and one regular logarithm. -/
private lemma inverseTangentCut {f g : ℂ → ℂ} (dg : DifferentiableAt ℂ g (-1)) (c : ℂ)
    (e : ∀ᶠ z in 𝓝 (-1:ℂ), Complex.log z = Complex.log (2-z) - c * f (g z)) :
    ¬ DifferentiableAt ℂ f (g (-1)) := by
  intro h
  have a := derivativeLogSlitPlane ((hasDerivAt_id' (-1:ℂ)).const_sub 2) (by norm_num [Complex.mem_slitPlane_iff])
  have b := (a.differentiableAt.sub ((h.comp _ dg).const_mul c)).congr_of_eventuallyEq e
  apply derivativeLogAcrossCut
  simpa using derivativeLog (hasDerivAt_id' (-1:ℂ)) (by simp) b.continuousAt

theorem derivativeArtanhAcrossCut : ¬ DifferentiableAt ℂ (fun z => (artanhValue z).getD 0) 2 := by
  rw [show (2:ℂ) = 1-(-1) by norm_num]
  apply inverseTangentCut ((hasDerivAt_id' (-1:ℂ)).const_sub 1).differentiableAt 2
  have c := ((hasDerivAt_id' (-1:ℂ)).const_sub 1).continuousAt
  filter_upwards [(continuousAt_const.sub (c.pow 2)).eventually_ne
    (show (1:ℂ)-(1-(-1))^2 ≠ 0 by norm_num)] with z hz
  rw [artanhAt _ hz]; simp only [Option.getD_some,sub_sub_cancel,show (1:ℂ)+(1-z) = 2-z by ring]; ring

theorem derivativeArctanAcrossCut : ¬ DifferentiableAt ℂ (fun z => (arctanValue z).getD 0) (-2*I) := by
  rw [show -2*I = (1-(-1))*(-I) by ring]
  have d := ((hasDerivAt_id' (-1:ℂ)).const_sub 1).mul_const (-I)
  apply inverseTangentCut d.differentiableAt (2*I)
  filter_upwards [(continuousAt_const.add (d.continuousAt.pow 2)).eventually_ne
    (show (1:ℂ)+((1-(-1))*(-I))^2 ≠ 0 by norm_num [mul_pow,Complex.I_sq])] with z hz
  rw [arctanAt _ hz,show I*((1-z)*(-I)) = 1-z by linear_combination (z-1)*Complex.I_sq]
  simp only [Option.getD_some,sub_sub_cancel,show (1:ℂ)+(1-z) = 2-z by ring]
  rw [mul_div_cancel₀ _ (by simp [Complex.I_ne_zero]),sub_sub_cancel]

theorem derivativePhaseAcrossCut :
    ¬ HasDerivAt (fun t : ℝ => (phaseValue ⟨-1,t⟩).getD 0) (-1) 0 := by
  intro h; apply derivativeAtan2AcrossCut
  have d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  have nz (t : ℝ) : (⟨-1,t⟩ : ℂ) ≠ 0 := fun e => (neg_ne_zero.mpr (one_ne_zero (α := ℝ))) (congrArg Complex.re e)
  simpa [Function.comp_def,phaseValue,nz] using d

/-- The branch at zero is constant, but the entire first-match value is id. -/
theorem derivativePiecewiseBoundary :
    ¬ HasDerivAt (fun t : ℝ => (choose [(some (t = 0),some 0),(some True,some t)]).getD 0) 0 0 := by
  intro h; apply (zero_ne_one (α := ℝ))
  apply h.unique
  apply (hasDerivAt_id' _).congr_of_eventuallyEq
  apply Eventually.of_forall; intro t; by_cases e : t = 0 <;> simp [choose,e]
end Verin.MustFail
