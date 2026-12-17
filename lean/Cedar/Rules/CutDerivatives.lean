module
public import Cedar.Rules.InverseDerivatives
public import Cedar.Rules.ComponentDerivatives

/-! Pointwise, open-domain versions of the path rules. No assumption on the
side from which the path approaches the point is needed. -/
public section
namespace Cedar.Rules
open Complex (I slitPlane slitPlane_ne_zero mem_slitPlane_iff)
open Filter Topology

/-- If w is off zero and on the negative axis then so is w + 1/w. -/
private lemma logGuard {w v : ℂ} (prod : w*v = 1)
    (h : 0 ≤ (w+v).re ∨ (w+v).im ≠ 0) : w ∈ slitPlane := by
  rw [← inv_eq_of_mul_eq_one_right prod, Complex.add_re, Complex.add_im,
    Complex.inv_re, Complex.inv_im] at h
  rw [mem_slitPlane_iff]; by_contra! bad
  have neg := lt_of_le_of_ne bad.1 (fun e => left_ne_zero_of_mul_eq_one prod (Complex.ext e bad.2))
  rcases h with hr|hi
  · exact (add_neg_of_neg_of_nonpos neg (div_nonpos_of_nonpos_of_nonneg bad.1
      (Complex.normSq_nonneg _))).not_ge hr
  · simp [bad.2] at hi

private lemma rootLogGuard (z w : ℂ) (e : w = 1+z^2) : z+w^(1/2:ℂ) ∈ slitPlane := by
  apply logGuard (v := -z+w^(1/2:ℂ))
  · linear_combination squareRootSquared w + e
  · left; rw [Complex.add_re,Complex.add_re,Complex.add_re,Complex.neg_re]; linarith [halfPowerRe w]

/-- The same two rays control the two logs and the single radical. -/
private lemma rays {z : ℂ} (h : z.im ≠ 0 ∨ -1 < z.re ∧ z.re < 1) :
    1+z ∈ slitPlane ∧ 1-z ∈ slitPlane ∧ 1-z^2 ∈ slitPlane := by
  simp only [mem_slitPlane_iff, sq, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, zero_add,
    zero_sub, neg_ne_zero]
  rcases h with h|⟨l,r⟩
  · refine ⟨.inr h,.inr h,?_⟩
    by_cases e : z.re = 0
    · left; rw [e]; nlinarith [sq_nonneg z.im]
    · right; rw [mul_comm z.im,← two_mul]; exact mul_ne_zero two_ne_zero (mul_ne_zero e h)
  · exact ⟨.inl (by linarith),.inl (by linarith),.inl (by nlinarith [sq_nonneg z.im])⟩

private lemma rotated {z : ℂ} (h : z.re ≠ 0 ∨ -1 < z.im ∧ z.im < 1) :
    1+I*z ∈ slitPlane ∧ 1-I*z ∈ slitPlane ∧ 1+z^2 ∈ slitPlane := by
  rw [show 1+z^2 = 1-(I*z)^2 by rw [mul_pow,Complex.I_sq]; ring]
  apply rays; rw [Complex.I_mul_re,Complex.I_mul_im]; grind

section Scalar
variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K ℂ]
variable {x : K} {u : K → ℂ} {du : ℂ}

theorem derivativeLogSlitPlane (h : HasDerivAt u du x) (guard : u x ∈ slitPlane) :
    HasDerivAt (fun t => Complex.log (u t)) ((u x)⁻¹*du) x :=
  derivativeLog h (slitPlane_ne_zero guard) (h.continuousAt.clog guard)

theorem derivativeConstantExponentSlitPlane (h : HasDerivAt u du x) (c : ℂ) (guard : u x ∈ slitPlane) :
    HasDerivAt (fun t => u t ^ c) (c*u x^(c-1)*du) x :=
  derivativeConstantExponent h c (slitPlane_ne_zero guard) (h.continuousAt.clog guard)

theorem derivativeSqrtSlitPlane (h : HasDerivAt u du x) (guard : u x ∈ slitPlane) :
    HasDerivAt (fun t => u t ^ (1/2:ℂ)) ((1/2:ℂ)*u x^(-1/2:ℂ)*du) x := by
  simpa only [show (1/2:ℂ)-1 = -1/2 by ring] using derivativeConstantExponentSlitPlane h (1/2) guard

omit [NormedAlgebra K ℂ] in
private lemma asinContinuous (h : ContinuousAt u x) (g : 1-u x^2 ∈ slitPlane) :
    ContinuousAt (fun t => arcsin (u t)) x := by
  unfold arcsin
  exact continuousAt_const.mul (((continuousAt_const.mul h).add
    ((continuousAt_const.sub (h.pow 2)).cpow continuousAt_const g)).clog
      (rootLogGuard (I*u x) (1-u x^2) (by rw [mul_pow,Complex.I_sq]; ring)))

theorem derivativeArcsinOffCut (h : HasDerivAt u du x)
    (guard : (u x).im ≠ 0 ∨ -1 < (u x).re ∧ (u x).re < 1) :
    HasDerivAt (fun t => arcsin (u t)) ((1-u x^2)^(-1/2:ℂ)*du) x :=
  derivativeArcsin h (slitPlane_ne_zero (rays guard).2.2) (asinContinuous h.continuousAt (rays guard).2.2)

theorem derivativeArccosOffCut (h : HasDerivAt u du x)
    (guard : (u x).im ≠ 0 ∨ -1 < (u x).re ∧ (u x).re < 1) :
    HasDerivAt (fun t => arccos (u t)) (-((1-u x^2)^(-1/2:ℂ))*du) x :=
  derivativeArccos h (slitPlane_ne_zero (rays guard).2.2)
    (continuousAt_const.sub (asinContinuous h.continuousAt (rays guard).2.2))

theorem derivativeArsinhOffCut (h : HasDerivAt u du x)
    (guard : (u x).re ≠ 0 ∨ -1 < (u x).im ∧ (u x).im < 1) :
    HasDerivAt (fun t => arsinh (u t)) ((1+u x^2)^(-1/2:ℂ)*du) x := by
  have g := (rotated guard).2.2
  apply derivativeArsinh h (slitPlane_ne_zero g)
  exact (h.continuousAt.add ((continuousAt_const.add (h.continuousAt.pow 2)).cpow
    continuousAt_const g)).clog (rootLogGuard _ _ rfl)

theorem derivativeArcoshOffCut (h : HasDerivAt u du x)
    (guard : (u x).im ≠ 0 ∨ 1 < (u x).re) :
    HasDerivAt (fun t => arcosh (u t)) ((u x+1)^(-1/2:ℂ)*(u x-1)^(-1/2:ℂ)*du) x := by
  have l : u x+1 ∈ slitPlane := by simp [mem_slitPlane_iff]; grind
  have r : u x-1 ∈ slitPlane := by simp [mem_slitPlane_iff]; grind
  apply derivativeArcosh h (slitPlane_ne_zero l) (slitPlane_ne_zero r)
  let p := (u x+1)^(1/2:ℂ)*(u x-1)^(1/2:ℂ)
  have e : p^2 = u x^2-1 := by unfold p; rw [mul_pow,squareRootSquared,squareRootSquared]; ring
  apply (h.continuousAt.add (((h.continuousAt.add continuousAt_const).cpow continuousAt_const l).mul
    ((h.continuousAt.sub continuousAt_const).cpow continuousAt_const r))).clog
  change u x + p ∈ slitPlane
  apply logGuard (v := u x-p) (by linear_combination -e)
  rw [show u x+p+(u x-p) = u x+u x by ring,Complex.add_re,Complex.add_im]; grind

theorem derivativeArctanOffCut (h : HasDerivAt u du x)
    (guard : (u x).re ≠ 0 ∨ -1 < (u x).im ∧ (u x).im < 1) :
    HasDerivAt (fun t => (arctanValue (u t)).getD 0) ((1+u x^2)⁻¹*du) x := by
  obtain ⟨l,r,g⟩ := rotated guard
  have nz := slitPlane_ne_zero g
  apply derivativeArctan h nz
  have c : ContinuousAt (fun t => I*u t) x := continuousAt_const.mul h.continuousAt
  apply (((continuousAt_const.add c).clog l).sub ((continuousAt_const.sub c).clog r)).div_const (2*I) |>.congr
  filter_upwards [(continuousAt_const.add (h.continuousAt.pow 2)).eventually_ne nz] with t ht
  rw [arctanAt _ ht]; rfl

theorem derivativeArtanhOffCut (h : HasDerivAt u du x)
    (guard : (u x).im ≠ 0 ∨ -1 < (u x).re ∧ (u x).re < 1) :
    HasDerivAt (fun t => (artanhValue (u t)).getD 0) ((1-u x^2)⁻¹*du) x := by
  obtain ⟨l,r,g⟩ := rays guard
  have nz := slitPlane_ne_zero g
  apply derivativeArtanh h nz
  apply (((continuousAt_const.add h.continuousAt).clog l).sub
    ((continuousAt_const.sub h.continuousAt).clog r)).div_const 2 |>.congr
  filter_upwards [(continuousAt_const.sub (h.continuousAt.pow 2)).eventually_ne nz] with t ht
  rw [artanhAt _ ht]; rfl
end Scalar

theorem derivativePhaseSlitPlane {x : ℝ} {u : ℝ → ℂ} {du : ℂ}
    (h : HasDerivAt u du x) (guard : u x ∈ slitPlane) :
    HasDerivAt (fun t => (phaseValue (u t)).getD 0) (imaginaryPartValue (du*(u x)⁻¹)) x :=
  derivativePhase h (slitPlane_ne_zero guard) ((Complex.continuousAt_arg guard).comp h.continuousAt)

theorem derivativeArctan2OffCut {x : ℝ} {a b : ℝ → ℝ} {da db : ℝ}
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (guard : 0 < a x ∨ b x ≠ 0) :
    HasDerivAt (fun t => Complex.arg ⟨a t,b t⟩) ((a x*db-b x*da)*(a x^2+b x^2)⁻¹) x := by
  have c : ContinuousAt (fun t => (⟨a t,b t⟩ : ℂ)) x := by
    convert (ha.ofReal_comp.add (hb.ofReal_comp.mul_const I)).continuousAt using 1
    funext t; apply Complex.ext <;> simp
  apply derivativeArctan2 ha hb _ ((Complex.continuousAt_arg guard).comp c)
  rcases guard with h|h
  · nlinarith [sq_nonneg (b x)]
  · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (a x)]
end Cedar.Rules
