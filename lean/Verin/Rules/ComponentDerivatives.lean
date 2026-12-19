module
public import Verin.Rules.Derivatives
public import Verin.Rules.ComplexParts
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public section
namespace Verin.Rules
open scoped ComplexConjugate
open Filter Topology
variable {x : ℝ} {u : ℝ → ℂ} {du : ℂ}

theorem derivativeConjugate (h : HasDerivAt u du x) :
    HasDerivAt (fun t => conj (u t)) (conj du) x :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x h

private lemma rePath (h : HasDerivAt u du x) : HasDerivAt (fun t => (u t).re) du.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

private lemma imPath (h : HasDerivAt u du x) : HasDerivAt (fun t => (u t).im) du.im x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

theorem derivativeRealPart (h : HasDerivAt u du x) :
    HasDerivAt (fun t => realPartValue (u t)) (realPartValue du) x := (rePath h).ofReal_comp

theorem derivativeImaginaryPart (h : HasDerivAt u du x) :
    HasDerivAt (fun t => imaginaryPartValue (u t)) (imaginaryPartValue du) x := (imPath h).ofReal_comp

theorem derivativeAbs (h : HasDerivAt u du x) (nz : u x ≠ 0) :
    HasDerivAt (fun t => absValue (u t)) (realPartValue (conj (u x)*du) / absValue (u x)) x := by
  have d := rePath ((derivativeConjugate h).mul h)
  have eq (z : ℂ) : (conj z*z).re = ‖z‖^2 := by rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  simp only [Pi.mul_apply,eq] at d
  have k := (d.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr nz))).ofReal_comp
  simp only [Real.sqrt_sq (norm_nonneg _)] at k
  convert k using 1
  · simp [absValue]
  simp [realPartValue,absValue,Complex.mul_re]; ring

theorem derivativeSign (h : HasDerivAt u du x) (nz : u x ≠ 0) :
    HasDerivAt (fun t => signValue (u t))
      ((du-signValue (u x)*realPartValue (conj (signValue (u x))*du))/absValue (u x)) x := by
  have p : absValue (u x) ≠ 0 := by simp [absValue,nz]
  have d := h.div (derivativeAbs h nz) p
  have e : realPartValue (conj (signValue (u x))*du) = realPartValue (conj (u x)*du)/absValue (u x) := by
    simp [signValue,nz,absValue,realPartValue,div_mul_eq_mul_div]
  rw [e,show signValue (u x) = u x/absValue (u x) by simp [signValue,nz,absValue]]
  apply HasDerivAt.congr_of_eventuallyEq (f := u / (fun t => absValue (u t)))
  · convert d using 1; field_simp
  · filter_upwards [h.continuousAt.eventually_ne nz] with t ht; simp [signValue,ht,absValue]

private lemma phasePath (h : HasDerivAt u du x) (nz : u x ≠ 0) (branch : ContinuousAt (fun t => (u t).arg) x) :
    HasDerivAt (fun t => (u t).arg) (du*(u x)⁻¹).im x := by
  have c : ContinuousAt (fun t => Complex.log (u t)) x := by
    exact (h.continuousAt.norm.log (norm_ne_zero_iff.mpr nz)).ofReal.add (branch.ofReal.mul continuousAt_const)
  simpa only [Complex.log_im,mul_comm] using imPath (derivativeLog h nz c)

theorem derivativePhase (h : HasDerivAt u du x) (nz : u x ≠ 0) (branch : ContinuousAt (fun t => (u t).arg) x) :
    HasDerivAt (fun t => (phaseValue (u t)).getD 0) (imaginaryPartValue (du*(u x)⁻¹)) x := by
  apply (phasePath h nz branch).ofReal_comp.congr_of_eventuallyEq
  filter_upwards [h.continuousAt.eventually_ne nz] with t ht; simp [phaseValue,ht]

theorem derivativeArctanXY {a b : ℝ → ℝ} {da db : ℝ}
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (nz : a x^2+b x^2 ≠ 0)
    (branch : ContinuousAt (fun t => Complex.arg ⟨a t,b t⟩) x) :
    HasDerivAt (fun t => Complex.arg ⟨a t,b t⟩) ((a x*db-b x*da)*(a x^2+b x^2)⁻¹) x := by
  have h : HasDerivAt (fun t => (⟨a t,b t⟩ : ℂ)) (⟨da,db⟩ : ℂ) x := by
    convert ha.ofReal_comp.add (hb.ofReal_comp.mul_const Complex.I) using 1
    · funext t; apply Complex.ext <;> simp
    · apply Complex.ext <;> simp
  have k : (⟨a x,b x⟩ : ℂ) ≠ 0 := by
    intro e; apply nz; simp [show a x = 0 from congrArg Complex.re e,show b x = 0 from congrArg Complex.im e]
  convert phasePath h k branch using 1
  simp [← div_eq_mul_inv,Complex.div_im,Complex.normSq_apply]; ring

section RealArgument
variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K ℂ] {a : K} {v : K → ℂ} {dv : ℂ}

private lemma realSide (h : HasDerivAt v dv a) (r : ∀ᶠ t in 𝓝 a, (v t).im = 0) (nz : v a ≠ 0) :
    ∀ᶠ t in 𝓝 a, signValue (v t) = signValue (v a) ∧ absValue (v t) = signValue (v a)*v t := by
  have real (z : ℂ) (p : z.im = 0) : (z.re:ℂ) = z := Complex.ext rfl p.symm
  have ra := real (v a) r.self_of_nhds
  have k : (v a).re ≠ 0 := by intro e; apply nz; rw [← ra,e,Complex.ofReal_zero]
  have c := Complex.continuous_re.continuousAt.comp h.continuousAt
  rcases k.lt_or_gt with l|l
  · filter_upwards [r,c.eventually (gt_mem_nhds l)] with t ht lt
    change (v t).re < 0 at lt
    rw [← ra,← real (v t) ht,signNegative _ l,signNegative _ lt,absNonpositive _ lt.le]; simp
  · filter_upwards [r,c.eventually (lt_mem_nhds l)] with t ht lt
    change 0 < (v t).re at lt
    rw [← ra,← real (v t) ht,signPositive _ l,signPositive _ lt,absNonnegative _ lt.le]; simp

theorem derivativeRealAbs (h : HasDerivAt v dv a) (r : ∀ᶠ t in 𝓝 a, (v t).im = 0) (nz : v a ≠ 0) :
    HasDerivAt (fun t => absValue (v t)) (signValue (v a)*dv) a :=
  (h.const_mul _).congr_of_eventuallyEq ((realSide h r nz).mono fun _ h => h.2)

theorem derivativeRealSign (h : HasDerivAt v dv a) (r : ∀ᶠ t in 𝓝 a, (v t).im = 0) (nz : v a ≠ 0) :
    HasDerivAt (fun t => signValue (v t)) 0 a :=
  (hasDerivAt_const a (signValue (v a))).congr_of_eventuallyEq ((realSide h r nz).mono fun _ h => h.1)
end RealArgument
end Verin.Rules
