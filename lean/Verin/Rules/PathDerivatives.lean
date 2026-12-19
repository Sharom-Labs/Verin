module
public import Verin.Rules.CutDerivatives
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.MeanValue

/-! Cut-free integer powers and the branch rules when a path stays real.
Reality is needed locally, not just at the point of differentiation. -/
public section
namespace Verin.Rules
open Complex (I slitPlane)
open Filter Topology

theorem derivativeIntegerPower {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K ℂ]
    {x : K} {u : K → ℂ} {du : ℂ} (h : HasDerivAt u du x) (n : ℤ) (nz : u x ≠ 0) :
    HasDerivAt (fun t => u t ^ (n:ℂ)) ((n:ℂ)*u x^((n:ℂ)-1)*du) x := by
  simpa only [Function.comp_def,Complex.cpow_intCast,← Int.cast_one (R := ℂ),← Int.cast_sub]
    using (hasDerivAt_zpow n (u x) (.inl nz)).comp x h

variable {x : ℝ} {u v : ℝ → ℂ} {du dv : ℂ}

private lemma upperLog (h : ContinuousAt u x) (up : ∀ᶠ t in 𝓝 x, 0 ≤ (u t).im) (nz : u x ≠ 0) :
    ContinuousAt (fun t => Complex.log (u t)) x := by
  by_cases g : u x ∈ slitPlane
  · exact h.clog g
  rw [Complex.mem_slitPlane_iff] at g; push Not at g
  have neg := lt_of_le_of_ne g.1 (fun e => nz (Complex.ext e g.2))
  exact (Complex.continuousWithinAt_log_of_re_neg_of_im_zero neg g.2).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h,up⟩)

private lemma realLog (h : ContinuousAt u x) (r : ∀ᶠ t in 𝓝 x, (u t).im = 0) (nz : u x ≠ 0) :
    ContinuousAt (fun t => Complex.log (u t)) x :=
  upperLog h (r.mono fun _ e => e.ge) nz

private lemma realRoot (h : ContinuousAt u x) (r : ∀ᶠ t in 𝓝 x, (u t).im = 0) (nz : u x ≠ 0) :
    ContinuousAt (fun t => u t ^ (1/2:ℂ)) x := by
  apply ((realLog h r nz).mul (continuousAt_const (y := (1/2:ℂ)))).cexp.congr
  filter_upwards [h.eventually_ne nz] with t ht using (Complex.cpow_def_of_ne_zero ht _).symm

theorem derivativeLogRealPath (h : HasDerivAt u du x) (r : ∀ᶠ t in 𝓝 x, (u t).im = 0) (nz : u x ≠ 0) :
    HasDerivAt (fun t => Complex.log (u t)) ((u x)⁻¹*du) x :=
  derivativeLog h nz (realLog h.continuousAt r nz)

theorem derivativeConstantExponentRealPath (h : HasDerivAt u du x) (c : ℂ)
    (r : ∀ᶠ t in 𝓝 x, (u t).im = 0) (nz : u x ≠ 0) :
    HasDerivAt (fun t => u t ^ c) (c*u x^(c-1)*du) x :=
  derivativeConstantExponent h c nz (realLog h.continuousAt r nz)

theorem derivativePowerRealPath (h : HasDerivAt u du x) (k : HasDerivAt v dv x)
    (r : ∀ᶠ t in 𝓝 x, (u t).im = 0) (nz : u x ≠ 0) :
    HasDerivAt (fun t => u t ^ v t)
      (u x ^ v x * (dv * Complex.log (u x) + v x * du * (u x)⁻¹)) x :=
  derivativePower h k nz (realLog h.continuousAt r nz)

theorem derivativePhaseRealPath (h : HasDerivAt u du x) (r : ∀ᶠ t in 𝓝 x, (u t).im = 0) (nz : u x ≠ 0) :
    HasDerivAt (fun t => (phaseValue (u t)).getD 0) (imaginaryPartValue (du*(u x)⁻¹)) x := by
  apply derivativePhase h nz
  simpa only [Function.comp_def,Complex.log_im] using
    Complex.continuous_im.continuousAt.comp (realLog h.continuousAt r nz)

private lemma realAsin (h : ContinuousAt u x) (r : ∀ᶠ t in 𝓝 x, (u t).im = 0) (nz : 1-u x^2 ≠ 0) :
    ContinuousAt (fun t => arcsin (u t)) x := by
  have a : ContinuousAt (fun t => 1-u t^2) x := continuousAt_const.sub (h.pow 2)
  have b := realRoot a (by filter_upwards [r] with t ht; simp [sq,ht]) nz
  exact continuousAt_const.mul (((continuousAt_const.mul h).add b).clog
    (rootLogGuard (I*u x) (1-u x^2) (by rw [mul_pow,Complex.I_sq]; ring)))

theorem derivativeArcsinRealPath (h : HasDerivAt u du x) (r : ∀ᶠ t in 𝓝 x, (u t).im = 0)
    (nz : 1-u x^2 ≠ 0) : HasDerivAt (fun t => arcsin (u t)) ((1-u x^2)^(-1/2:ℂ)*du) x :=
  derivativeArcsin h nz (realAsin h.continuousAt r nz)

theorem derivativeArccosRealPath (h : HasDerivAt u du x) (r : ∀ᶠ t in 𝓝 x, (u t).im = 0)
    (nz : 1-u x^2 ≠ 0) : HasDerivAt (fun t => arccos (u t)) (-((1-u x^2)^(-1/2:ℂ))*du) x :=
  derivativeArccos h nz (continuousAt_const.sub (realAsin h.continuousAt r nz))

theorem derivativeArtanhRealPath (h : HasDerivAt u du x) (r : ∀ᶠ t in 𝓝 x, (u t).im = 0)
    (nz : 1-u x^2 ≠ 0) : HasDerivAt (fun t => (artanhValue (u t)).getD 0) ((1-u x^2)⁻¹*du) x := by
  have p : (1+u x)*(1-u x) ≠ 0 := by rwa [show (1+u x)*(1-u x) = 1-u x^2 by ring]
  have a := realLog (u := fun t => 1+u t) (continuousAt_const.add h.continuousAt)
    (by filter_upwards [r] with t ht; simp [ht]) (left_ne_zero_of_mul p)
  have b := realLog (u := fun t => 1-u t) (continuousAt_const.sub h.continuousAt)
    (by filter_upwards [r] with t ht; simp [ht]) (right_ne_zero_of_mul p)
  apply derivativeArtanh h nz
  apply ((a.sub b).div_const 2).congr
  filter_upwards [(continuousAt_const.sub (h.continuousAt.pow 2)).eventually_ne nz] with t ht
  rw [artanhAt _ ht]; rfl

private lemma rootIm {z : ℂ} (e : z.im = 0) : 0 ≤ (z^(1/2:ℂ)).im := by
  rw [one_div,Complex.cpow_inv_two_im_eq_sqrt e.ge]; exact Real.sqrt_nonneg _

/-- For real z both principal roots are in the closed first quadrant.
Their product approaches the logarithm cut from the allowed side. -/
theorem derivativeArcoshRealPath (h : HasDerivAt u du x) (r : ∀ᶠ t in 𝓝 x, (u t).im = 0)
    (l : u x+1 ≠ 0) (k : u x-1 ≠ 0) :
    HasDerivAt (fun t => arcosh (u t)) ((u x+1)^(-1/2:ℂ)*(u x-1)^(-1/2:ℂ)*du) x := by
  have a := realRoot (u := fun t => u t+1) (h.continuousAt.add continuousAt_const)
    (by filter_upwards [r] with t ht; simp [ht]) l
  have b := realRoot (u := fun t => u t-1) (h.continuousAt.sub continuousAt_const)
    (by filter_upwards [r] with t ht; simp [ht]) k
  apply derivativeArcosh h l k
  apply upperLog (h.continuousAt.add (a.mul b))
  · filter_upwards [r] with t ht
    simp only [Pi.add_apply,Pi.mul_apply,Complex.add_im,ht,zero_add,Complex.mul_im]
    exact add_nonneg (mul_nonneg (halfPowerRe _) (rootIm (by simp [ht])))
      (mul_nonneg (rootIm (by simp [ht])) (halfPowerRe _))
  · let p := (u x+1)^(1/2:ℂ)*(u x-1)^(1/2:ℂ)
    have e : p^2 = u x^2-1 := by unfold p; rw [mul_pow,squareRootSquared,squareRootSquared]; ring
    exact left_ne_zero_of_mul_eq_one (show (u x+p)*(u x-p) = 1 by linear_combination -e)

variable {a b : ℝ → ℝ} {da : ℝ}

/-- A fixed vertical coordinate cannot cross the angle cut. -/
theorem derivativeArctanXYFixedY (ha : HasDerivAt a da x) (y : ℝ) (nz : a x^2+y^2 ≠ 0) :
    HasDerivAt (fun t => Complex.arg ⟨a t,y⟩) ((-y*da)*(a x^2+y^2)⁻¹) x := by
  have hb := hasDerivAt_const x y
  by_cases g : 0 < a x ∨ y ≠ 0
  · simpa [neg_mul] using derivativeArctanXYOffCut ha hb g
  push Not at g; obtain ⟨n,rfl⟩ := g
  have neg : a x < 0 := lt_of_le_of_ne n (by intro e; simp [e] at nz)
  simp only [neg_zero,zero_mul]
  apply (hasDerivAt_const x Real.pi).congr_of_eventuallyEq
  filter_upwards [ha.continuousAt.eventually_lt continuousAt_const neg] with t ht
  exact Complex.arg_eq_pi_iff.mpr ⟨ht,rfl⟩

/-- A symbolically vanishing numerator must vanish on a neighborhood,
not just at x. Near a cut point the slope b/a is therefore constant. -/
theorem derivativeArctanXYZeroRate (nz : a x^2+b x^2 ≠ 0)
    (rate : ∀ᶠ t in 𝓝 x, ∃ p q, HasDerivAt a p t ∧ HasDerivAt b q t ∧ a t*q-b t*p = 0) :
    HasDerivAt (fun t => Complex.arg ⟨a t,b t⟩) 0 x := by
  obtain ⟨p,q,ha,hb,h⟩ := rate.self_of_nhds
  by_cases g : 0 < a x ∨ b x ≠ 0
  · simpa [h] using derivativeArctanXYOffCut ha hb g
  push Not at g
  have neg : a x < 0 := lt_of_le_of_ne g.1 (by intro e; simp [e,g.2] at nz)
  obtain ⟨ε,pos,ball⟩ := Metric.eventually_nhds_iff.mp
    (rate.and (ha.continuousAt.eventually_lt continuousAt_const neg))
  have d (t) (ht : t ∈ Metric.ball x ε) : HasDerivAt (b/a) 0 t := by
    obtain ⟨⟨i,j,u,v,e⟩,n⟩ := ball ht
    simpa [mul_comm j,e] using v.div u n.ne
  apply (hasDerivAt_const x Real.pi).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds x pos] with t ht
  have e := (convex_ball x ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := b/a)
    (fun y hy => (d y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => by rw [fderivWithin_of_isOpen Metric.isOpen_ball hy,(d y hy).hasFDerivAt.fderiv]; simp)
    ht (Metric.mem_ball_self pos)
  have n : a t < 0 := (ball ht).2
  simp [g.2,div_eq_zero_iff,n.ne] at e
  exact Complex.arg_eq_pi_iff.mpr ⟨n,e⟩
end Verin.Rules
