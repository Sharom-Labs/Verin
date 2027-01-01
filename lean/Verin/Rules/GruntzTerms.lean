module
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Verin.Rules.LimitLeading
public import Verin.Rules.SeriesBranches

/-! Leading terms in a scale `ω → 0⁺` with any real exponent. The
coefficient may still vary, but more slowly than every power of `ω`. That
slowness is a hypothesis wherever a proof needs it, never a convention:
a coefficient such as `1/ω` would otherwise change the exponent.

`f = c·ω^e·(1 + r)` with `r = O(ω^δ)`, `δ > 0`, is the form the generalized
Gruntz step keeps. `f - c·ω^e = O(ω^(e + δ))` is the form an expansion gives.
They agree when `c` and `1/c` are slow. -/
@[expose] public section
namespace Verin.Rules
open Filter Topology Asymptotics

variable {α : Type*} {l : Filter α} {ω : α → ℝ} {f g c d : α → ℂ} {a b e : ℝ}

/-- `c` is smaller than every negative power of the scale. -/
def SlowIn (l : Filter α) (ω : α → ℝ) (c : α → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → c =O[l] fun x => ω x ^ (-ε)

/-- `f = c·ω^e·(1 + O(ω^δ))` for some positive `δ`. -/
def GeneralizedTerm (l : Filter α) (ω : α → ℝ) (f c : α → ℂ) (e : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ r : α → ℂ, (r =O[l] fun x => ω x ^ δ) ∧
    ∀ᶠ x in l, f x = c x * ((ω x ^ e : ℝ) : ℂ) * (1 + r x)

/-- `f = c·ω^e + O(ω^(e + δ))` for some positive `δ`. -/
def GeneralizedError (l : Filter α) (ω : α → ℝ) (f c : α → ℂ) (e : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    (fun x => f x - c x * ((ω x ^ e : ℝ) : ℂ)) =O[l] fun x => ω x ^ (e + δ)

private lemma scalePositive (small : Tendsto ω l (𝓝[>] 0)) : ∀ᶠ x in l, 0 < ω x :=
  small.eventually self_mem_nhdsWithin

private lemma powerSmall (small : Tendsto ω l (𝓝[>] 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x => ω x ^ δ) l (𝓝 0) := by
  have h := (small.mono_right nhdsWithin_le_nhds).rpow_const (p := δ) (Or.inr hδ.le)
  rwa [Real.zero_rpow hδ.ne'] at h

private lemma powerOrder (small : Tendsto ω l (𝓝[>] 0)) {δ η : ℝ} (h : δ ≤ η) :
    (fun x => ω x ^ η) =O[l] fun x => ω x ^ δ := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [small.eventually (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))] with x hx
  have pos : 0 < ω x := hx.1
  have low : ω x ≤ 1 := le_of_lt hx.2
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg pos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg pos.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge pos low h

private lemma powerCast (e : ℝ) :
    (fun x => ((ω x ^ e : ℝ) : ℂ)) =O[l] fun x => ω x ^ e :=
  IsBigO.of_bound 1 (Eventually.of_forall fun _ =>
    (Complex.norm_real _).le.trans (one_mul _).ge)

private lemma termSize (small : Tendsto ω l (𝓝[>] 0)) (slow : SlowIn l ω c)
    (h : GeneralizedTerm l ω f c e) {ε : ℝ} (hε : 0 < ε) :
    f =O[l] fun x => ω x ^ (e - ε) := by
  obtain ⟨δ, hδ, r, hr, ef⟩ := h
  have bounded : (fun x => 1 + r x) =O[l] fun _ => (1:ℝ) :=
    ((hr.trans_tendsto (powerSmall small hδ)).const_add 1).isBigO_one ℝ
  refine (((slow ε hε).mul (powerCast e)).mul bounded).congr'
    (ef.mono fun _ h => h.symm) ?_
  filter_upwards [scalePositive small] with x pos
  rw [mul_one, ← Real.rpow_add pos]
  congr 1; ring

/-- From the relative form to the additive one. -/
theorem limitGeneralizedError (small : Tendsto ω l (𝓝[>] 0)) (slow : SlowIn l ω c)
    (h : GeneralizedTerm l ω f c e) : GeneralizedError l ω f c e := by
  obtain ⟨δ, hδ, r, hr, ef⟩ := h
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  refine (((slow (δ / 2) (half_pos hδ)).mul (powerCast (ω := ω) e)).mul hr).congr' ?_ ?_
  · filter_upwards [ef] with x hx
    rw [hx]; ring
  · filter_upwards [scalePositive small] with x pos
    rw [← Real.rpow_add pos, ← Real.rpow_add pos]
    congr 1; ring

private lemma quotientForm {f c w : ℂ} (hc : c ≠ 0) (hw : w ≠ 0) :
    f = c * w * (1 + (f - c * w) * c⁻¹ * w⁻¹) := by
  have e : c * w * (1 + (f - c * w) * c⁻¹ * w⁻¹) =
      c * w + (f - c * w) * (c * c⁻¹) * (w * w⁻¹) := by ring
  rw [e, mul_inv_cancel₀ hc, mul_inv_cancel₀ hw]; ring

/-- From an additive remainder to the relative one. The coefficient must be
nonzero along the approach, and its reciprocal slow: this is where a
cancelled leading coefficient is refused. -/
theorem limitGeneralizedFromError (small : Tendsto ω l (𝓝[>] 0))
    (nonzero : ∀ᶠ x in l, c x ≠ 0) (slow : SlowIn l ω fun x => (c x)⁻¹)
    (h : GeneralizedError l ω f c e) : GeneralizedTerm l ω f c e := by
  obtain ⟨δ, hδ, err⟩ := h
  refine ⟨δ / 2, half_pos hδ,
    fun x => (f x - c x * ((ω x ^ e : ℝ) : ℂ)) * (c x)⁻¹ * ((ω x ^ (-e) : ℝ) : ℂ), ?_, ?_⟩
  · refine ((err.mul (slow (δ / 2) (half_pos hδ))).mul (powerCast (-e))).congr'
      EventuallyEq.rfl ?_
    filter_upwards [scalePositive small] with x pos
    rw [← Real.rpow_add pos, ← Real.rpow_add pos]
    congr 1; ring
  · filter_upwards [nonzero, scalePositive small] with x hc pos
    have hw : ((ω x ^ e : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos pos e).ne'
    rw [Real.rpow_neg pos.le, Complex.ofReal_inv]
    exact quotientForm hc hw

/-- Exponents add, without any condition on the coefficients. -/
theorem limitGeneralizedProduct (small : Tendsto ω l (𝓝[>] 0))
    (hf : GeneralizedTerm l ω f c a) (hg : GeneralizedTerm l ω g d b) :
    GeneralizedTerm l ω (fun x => f x * g x) (fun x => c x * d x) (a + b) := by
  obtain ⟨δ, hδ, r, hr, ef⟩ := hf
  obtain ⟨η, hη, s, hs, eg⟩ := hg
  have hr' := hr.trans (powerOrder small (min_le_left δ η))
  have hs' := hs.trans (powerOrder small (min_le_right δ η))
  have bounded : s =O[l] fun _ => (1:ℝ) :=
    (hs.trans_tendsto (powerSmall small hη)).isBigO_one ℝ
  have both : (fun x => r x * s x) =O[l] fun x => ω x ^ min δ η :=
    (hr'.mul bounded).congr_right fun _ => mul_one _
  refine ⟨min δ η, lt_min hδ hη, fun x => r x + s x + r x * s x, (hr'.add hs').add both, ?_⟩
  filter_upwards [ef, eg, scalePositive small] with x hx hy pos
  rw [hx, hy, Real.rpow_add pos, Complex.ofReal_mul]; ring

private lemma errorSum {ι : Type*} (s : Finset ι) (small : Tendsto ω l (𝓝[>] 0))
    {f c : ι → α → ℂ} {m : ℝ} (h : ∀ i ∈ s, GeneralizedError l ω (f i) (c i) m) :
    GeneralizedError l ω (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, c i x) m := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨1, one_pos, (isBigO_zero (E' := ℂ) _ l).congr_left fun x => ?_⟩
    simp only [Finset.sum_empty, zero_mul, sub_zero]
  | cons i s hi ih =>
    obtain ⟨δ, hδ, p⟩ := h i (Finset.mem_cons_self i s)
    obtain ⟨η, hη, q⟩ := ih fun j hj => h j (Finset.mem_cons_of_mem hj)
    have p' := p.trans (powerOrder small
      (show m + min δ η ≤ m + δ by linarith [min_le_left δ η]))
    have q' := q.trans (powerOrder small
      (show m + min δ η ≤ m + η by linarith [min_le_right δ η]))
    refine ⟨min δ η, lt_min hδ hη, (p'.add q').congr_left fun x => ?_⟩
    simp only [Finset.sum_cons]; ring

/-- A sum keeps the terms of least exponent. Their coefficients must not
cancel, and the reciprocal of their sum must be slow. -/
theorem limitGeneralizedSum {ι : Type*} (s : Finset ι) (small : Tendsto ω l (𝓝[>] 0))
    {f c : ι → α → ℂ} {e : ι → ℝ} {m : ℝ}
    (terms : ∀ i ∈ s, GeneralizedTerm l ω (f i) (c i) (e i))
    (slow : ∀ i ∈ s, SlowIn l ω (c i)) (least : ∀ i ∈ s, m ≤ e i)
    (nonzero : ∀ᶠ x in l, (∑ i ∈ s, if e i = m then c i x else 0) ≠ 0)
    (reciprocal : SlowIn l ω fun x => (∑ i ∈ s, if e i = m then c i x else 0)⁻¹) :
    GeneralizedTerm l ω (fun x => ∑ i ∈ s, f i x)
      (fun x => ∑ i ∈ s, if e i = m then c i x else 0) m := by
  refine limitGeneralizedFromError small nonzero reciprocal ?_
  refine errorSum (c := fun i x => if e i = m then c i x else 0) s small fun i hi => ?_
  rcases (least i hi).eq_or_lt with h | h
  · have k : (fun x => if e i = m then c i x else 0) = c i := funext fun _ => ite_eq_left h.symm
    have t := limitGeneralizedError small (slow i hi) (terms i hi)
    rw [← h, ← k] at t
    exact t
  · have k : ∀ x, (if e i = m then c i x else 0) = 0 := fun _ => ite_eq_right h.ne'
    have pos : 0 < (e i - m) / 2 := by linarith
    refine ⟨(e i - m) / 2, pos,
      (termSize small (slow i hi) (terms i hi) pos).congr (fun x => ?_) (fun x => ?_)⟩
    · simp only [k, zero_mul, sub_zero]
    · congr 1; ring

private lemma errorSize (small : Tendsto ω l (𝓝[>] 0)) (slow : SlowIn l ω c)
    (h : GeneralizedError l ω f c e) {ε : ℝ} (hε : 0 < ε) :
    f =O[l] fun x => ω x ^ (e - ε) := by
  obtain ⟨δ, hδ, err⟩ := h
  have rest := err.trans (powerOrder small (show e - ε ≤ e + δ by linarith))
  have main : (fun x => c x * ((ω x ^ e : ℝ) : ℂ)) =O[l] fun x => ω x ^ (e - ε) := by
    refine ((slow ε hε).mul (powerCast e)).congr' EventuallyEq.rfl ?_
    filter_upwards [scalePositive small] with x pos
    rw [← Real.rpow_add pos]
    congr 1; ring
  exact (rest.add main).congr_left fun x => sub_add_cancel _ _

/-- A sum whose leading coefficient may vanish, such as `a·ω⁻¹ + 1` with a
parameter `a`. The additive form doesn't ask for a nonzero coefficient; a
later division, real power, logarithm, or infinite limit does. -/
theorem limitGeneralizedSumError {ι : Type*} (s : Finset ι) (small : Tendsto ω l (𝓝[>] 0))
    {f c : ι → α → ℂ} {e : ι → ℝ} {m : ℝ}
    (terms : ∀ i ∈ s, GeneralizedError l ω (f i) (c i) (e i))
    (slow : ∀ i ∈ s, SlowIn l ω (c i)) (least : ∀ i ∈ s, m ≤ e i) :
    GeneralizedError l ω (fun x => ∑ i ∈ s, f i x)
      (fun x => ∑ i ∈ s, if e i = m then c i x else 0) m := by
  refine errorSum (c := fun i x => if e i = m then c i x else 0) s small fun i hi => ?_
  rcases (least i hi).eq_or_lt with h | h
  · have k : (fun x => if e i = m then c i x else 0) = c i := funext fun _ => ite_eq_left h.symm
    have t := terms i hi
    rw [← h, ← k] at t
    exact t
  · have k : ∀ x, (if e i = m then c i x else 0) = 0 := fun _ => ite_eq_right h.ne'
    have pos : 0 < (e i - m) / 2 := by linarith
    refine ⟨(e i - m) / 2, pos,
      (errorSize small (slow i hi) (terms i hi) pos).congr (fun x => ?_) (fun x => ?_)⟩
    · simp only [k, zero_mul, sub_zero]
    · congr 1; ring

/-- Products in the additive form, for coefficients that may vanish. -/
theorem limitGeneralizedProductError (small : Tendsto ω l (𝓝[>] 0)) (slowC : SlowIn l ω c)
    (slowD : SlowIn l ω d) (hf : GeneralizedError l ω f c a) (hg : GeneralizedError l ω g d b) :
    GeneralizedError l ω (fun x => f x * g x) (fun x => c x * d x) (a + b) := by
  obtain ⟨δ, hδ, p⟩ := hf
  have size := errorSize small slowD hg (half_pos hδ)
  obtain ⟨η, hη, q⟩ := hg
  have first : (fun x => (f x - c x * ((ω x ^ a : ℝ) : ℂ)) * g x) =O[l]
      fun x => ω x ^ (a + b + δ / 2) := by
    refine (p.mul size).congr' EventuallyEq.rfl ?_
    filter_upwards [scalePositive small] with x pos
    rw [← Real.rpow_add pos]
    congr 1; ring
  have second : (fun x => c x * ((ω x ^ a : ℝ) : ℂ) * (g x - d x * ((ω x ^ b : ℝ) : ℂ))) =O[l]
      fun x => ω x ^ (a + b + η / 2) := by
    refine (((slowC (η / 2) (half_pos hη)).mul (powerCast a)).mul q).congr' EventuallyEq.rfl ?_
    filter_upwards [scalePositive small] with x pos
    rw [← Real.rpow_add pos, ← Real.rpow_add pos]
    congr 1; ring
  have first' := first.trans (powerOrder small
    (show a + b + min (δ / 2) (η / 2) ≤ a + b + δ / 2 by linarith [min_le_left (δ / 2) (η / 2)]))
  have second' := second.trans (powerOrder small
    (show a + b + min (δ / 2) (η / 2) ≤ a + b + η / 2 by linarith [min_le_right (δ / 2) (η / 2)]))
  refine ⟨min (δ / 2) (η / 2), lt_min (half_pos hδ) (half_pos hη),
    (first'.add second').congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [scalePositive small] with x pos
  rw [Real.rpow_add pos, Complex.ofReal_mul]; ring

/-- The limits that hold whether or not the coefficient vanishes. -/
theorem limitGeneralizedErrorLimit (small : Tendsto ω l (𝓝[>] 0)) (slow : SlowIn l ω c)
    (h : GeneralizedError l ω f c e) :
    (0 < e → Tendsto f l (𝓝 0)) ∧ (e = 0 → Tendsto (fun x => f x - c x) l (𝓝 0)) := by
  refine ⟨fun he => ?_, fun he => ?_⟩
  · exact (errorSize small slow h (half_pos he)).trans_tendsto
      (powerSmall small (show 0 < e - e / 2 by linarith))
  · subst he
    obtain ⟨δ, hδ, err⟩ := h
    refine (err.trans_tendsto (powerSmall small (show 0 < 0 + δ by linarith))).congr fun x => ?_
    rw [Real.rpow_zero, Complex.ofReal_one, mul_one]

private lemma unitSeries (small : Tendsto ω l (𝓝[>] 0)) {h : ℂ → ℂ} {r : α → ℂ} {δ : ℝ}
    (diff : DifferentiableAt ℂ h 1) (one : h 1 = 1) (hδ : 0 < δ)
    (hr : r =O[l] fun x => ω x ^ δ) :
    (fun x => h (1 + r x) - 1) =O[l] fun x => ω x ^ δ := by
  have t : Tendsto (fun x => 1 + r x) l (𝓝 1) := by
    simpa only [add_zero] using (hr.trans_tendsto (powerSmall small hδ)).const_add (1:ℂ)
  have s : (fun x => h (1 + r x) - 1) =O[l] r :=
    (diff.isBigO_sub.comp_tendsto t).congr
      (fun x => by simp only [Function.comp_apply, one])
      (fun x => by simp only [Function.comp_apply]; ring)
  exact s.trans hr

private lemma unitNonzero (small : Tendsto ω l (𝓝[>] 0)) {r : α → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hr : r =O[l] fun x => ω x ^ δ) : ∀ᶠ x in l, 1 + r x ≠ 0 := by
  have t : Tendsto (fun x => 1 + r x) l (𝓝 1) := by
    simpa only [add_zero] using (hr.trans_tendsto (powerSmall small hδ)).const_add (1:ℂ)
  exact t.eventually_ne one_ne_zero

/-- Integer powers, for a coefficient in any direction. For a negative
exponent the coefficient must also be nonzero, or the value is undefined:
`limitEventuallyNonzero` gives that the base is nonzero there. -/
theorem limitGeneralizedIntegerPower (small : Tendsto ω l (𝓝[>] 0))
    (h : GeneralizedTerm l ω f c e) (n : ℤ) (_defined : 0 ≤ n ∨ ∀ᶠ x in l, c x ≠ 0) :
    GeneralizedTerm l ω (fun x => f x ^ n) (fun x => c x ^ n) (e * n) := by
  obtain ⟨δ, hδ, r, hr, ef⟩ := h
  have diff : DifferentiableAt ℂ (fun z : ℂ => z ^ n) 1 :=
    (hasDerivAt_zpow n (1:ℂ) (Or.inl one_ne_zero)).differentiableAt
  refine ⟨δ, hδ, fun x => (1 + r x) ^ n - 1,
    unitSeries small diff (one_zpow n) hδ hr, ?_⟩
  filter_upwards [ef, scalePositive small] with x hx pos
  have p : ω x ^ (e * n) = (ω x ^ e) ^ n := by
    rw [Real.rpow_mul pos.le, Real.rpow_intCast]
  rw [hx, p, mul_zpow, mul_zpow, Complex.ofReal_zpow]; ring

/-- Real powers need a positive coefficient. Then no branch is crossed. -/
theorem limitGeneralizedPower (small : Tendsto ω l (𝓝[>] 0)) {k : α → ℝ}
    (positive : ∀ᶠ x in l, 0 < k x) (h : GeneralizedTerm l ω f (fun x => (k x : ℂ)) e) (p : ℝ) :
    GeneralizedTerm l ω (fun x => f x ^ (p : ℂ)) (fun x => ((k x ^ p : ℝ) : ℂ)) (e * p) := by
  obtain ⟨δ, hδ, r, hr, ef⟩ := h
  have diff : DifferentiableAt ℂ (fun z : ℂ => z ^ (p : ℂ)) 1 :=
    ((hasDerivAt_id' (1:ℂ)).cpow_const Complex.one_mem_slitPlane).differentiableAt
  refine ⟨δ, hδ, fun x => (1 + r x) ^ (p : ℂ) - 1,
    unitSeries small diff (Complex.one_cpow _) hδ hr, ?_⟩
  filter_upwards [ef, positive, scalePositive small, unitNonzero small hδ hr] with x hx hk pos hu
  have hw : 0 < ω x ^ e := Real.rpow_pos_of_pos pos e
  have hx' : f x = ((k x * ω x ^ e : ℝ) : ℂ) * (1 + r x) := by
    rw [Complex.ofReal_mul]; exact hx
  have split := (seriesSplitPositive (mul_pos hk hw) 1 hu (p : ℂ)).2
  simp only [Real.rpow_one, Complex.ofReal_one, one_mul] at split
  have q : (k x * ω x ^ e) ^ p = k x ^ p * ω x ^ (e * p) := by
    rw [Real.mul_rpow hk.le hw.le, ← Real.rpow_mul pos.le]
  rw [hx', split, ← Complex.ofReal_cpow (mul_pos hk hw).le, q, Complex.ofReal_mul]; ring

private lemma expSmall (small : Tendsto ω l (𝓝[>] 0)) {u : α → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hu : u =O[l] fun x => ω x ^ δ) :
    (fun x => Complex.exp (u x) - 1) =O[l] fun x => ω x ^ δ := by
  have diff : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (z - 1)) 1 :=
    ((hasDerivAt_id' (1:ℂ)).sub_const 1).cexp.differentiableAt
  have one : Complex.exp ((1:ℂ) - 1) = 1 := by rw [sub_self, Complex.exp_zero]
  refine (unitSeries small diff one hδ hu).congr_left fun x => ?_
  simp only [add_sub_cancel_left]

/-- The exponential of a term with a positive exponent tends to one. -/
theorem limitGeneralizedExpSmall (small : Tendsto ω l (𝓝[>] 0)) (he : 0 < e)
    (slow : SlowIn l ω c) (h : GeneralizedTerm l ω f c e) :
    GeneralizedTerm l ω (fun x => Complex.exp (f x)) (fun _ => 1) 0 := by
  have size : f =O[l] fun x => ω x ^ (e / 2) :=
    (termSize small slow h (half_pos he)).congr_right fun x => by congr 1; ring
  refine ⟨e / 2, half_pos he, fun x => Complex.exp (f x) - 1,
    expSmall small (half_pos he) size, Eventually.of_forall fun x => ?_⟩
  change Complex.exp (f x) = 1 * ((ω x ^ (0:ℝ) : ℝ) : ℂ) * (1 + (Complex.exp (f x) - 1))
  rw [Real.rpow_zero, Complex.ofReal_one]; ring

/-- At exponent zero the coefficient moves into the exponential. It has to be
slow itself: a bounded relative error is not a bounded absolute error. -/
theorem limitGeneralizedExp (small : Tendsto ω l (𝓝[>] 0)) (slow : SlowIn l ω c)
    (h : GeneralizedTerm l ω f c 0) :
    GeneralizedTerm l ω (fun x => Complex.exp (f x)) (fun x => Complex.exp (c x)) 0 := by
  obtain ⟨δ, hδ, err⟩ := limitGeneralizedError small slow h
  have err' : (fun x => f x - c x) =O[l] fun x => ω x ^ δ :=
    err.congr (fun x => by rw [Real.rpow_zero, Complex.ofReal_one, mul_one])
      (fun x => by rw [zero_add])
  refine ⟨δ, hδ, fun x => Complex.exp (f x - c x) - 1, expSmall small hδ err',
    Eventually.of_forall fun x => ?_⟩
  have split : Complex.exp (f x) = Complex.exp (c x) * Complex.exp (f x - c x) := by
    rw [← Complex.exp_add]; congr 1; ring
  change Complex.exp (f x) =
    Complex.exp (c x) * ((ω x ^ (0:ℝ) : ℝ) : ℂ) * (1 + (Complex.exp (f x - c x) - 1))
  rw [split, Real.rpow_zero, Complex.ofReal_one]; ring

/-- `log f = log k + e·log ω + O(ω^δ)`. The total coefficient must be nonzero,
with a slow reciprocal: `log k` and `e·log ω` can cancel. -/
theorem limitGeneralizedLog (small : Tendsto ω l (𝓝[>] 0)) {k : α → ℝ}
    (positive : ∀ᶠ x in l, 0 < k x) (h : GeneralizedTerm l ω f (fun x => (k x : ℂ)) e)
    (nonzero : ∀ᶠ x in l, ((Real.log (k x) + e * Real.log (ω x) : ℝ) : ℂ) ≠ 0)
    (slow : SlowIn l ω fun x => ((Real.log (k x) + e * Real.log (ω x) : ℝ) : ℂ)⁻¹) :
    GeneralizedTerm l ω (fun x => Complex.log (f x))
      (fun x => ((Real.log (k x) + e * Real.log (ω x) : ℝ) : ℂ)) 0 := by
  obtain ⟨δ, hδ, r, hr, ef⟩ := h
  have diff : DifferentiableAt ℂ (fun z : ℂ => Complex.log z + 1) 1 :=
    (DifferentiableAt.clog differentiableAt_fun_id Complex.one_mem_slitPlane).add_const 1
  have one : Complex.log 1 + 1 = 1 := by rw [Complex.log_one, zero_add]
  refine limitGeneralizedFromError small nonzero slow ⟨δ, hδ, ?_⟩
  refine (unitSeries small diff one hδ hr).congr' ?_
    (Eventually.of_forall fun x => by rw [zero_add])
  filter_upwards [ef, positive, scalePositive small, unitNonzero small hδ hr] with x hx hk pos hu
  have hw : 0 < ω x ^ e := Real.rpow_pos_of_pos pos e
  have hx' : f x = ((k x * ω x ^ e : ℝ) : ℂ) * (1 + r x) := by
    rw [Complex.ofReal_mul]; exact hx
  rw [hx', Complex.log_ofReal_mul (mul_pos hk hw) hu, Real.log_mul hk.ne' hw.ne',
    Real.log_rpow pos, Real.rpow_zero, Complex.ofReal_one]
  ring

lemma generalizedTermNonzero (small : Tendsto ω l (𝓝[>] 0))
    (h : GeneralizedTerm l ω f c e) (nonzero : ∀ᶠ x in l, c x ≠ 0) : ∀ᶠ x in l, f x ≠ 0 := by
  obtain ⟨δ, hδ, r, hr, ef⟩ := h
  filter_upwards [ef, nonzero, scalePositive small, unitNonzero small hδ hr] with x hx hc pos hu
  rw [hx]
  exact mul_ne_zero (mul_ne_zero hc
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos pos e).ne')) hu

/-- Guards `f ≠ 0` hold near the limit where the leading coefficient stays
nonzero, so a value under such a guard has the limit that it has without it.
No slowness is needed. -/
theorem limitEventuallyNonzero (small : Tendsto ω l (𝓝[>] 0))
    (h : GeneralizedTerm l ω f c e) (nonzero : ∀ᶠ x in l, c x ≠ 0) :
    (∀ᶠ x in l, f x ≠ 0) ∧
      ∀ {β : Type*} {g k : α → β} {L : Filter β}, (∀ x, f x ≠ 0 → g x = k x) →
        (Tendsto g l L ↔ Tendsto k l L) :=
  have away := generalizedTermNonzero small h nonzero
  ⟨away, fun same => tendsto_congr' (away.mono same)⟩

/-- The sign of the exponent decides. At exponent zero `f` and `c` are
equivalent, so the limit of `c`, finite or not, is the limit of `f`. -/
theorem limitGeneralizedLeadingTerm (small : Tendsto ω l (𝓝[>] 0))
    (h : GeneralizedTerm l ω f c e) :
    (0 < e → SlowIn l ω c → Tendsto f l (𝓝 0)) ∧
    (e = 0 → f ~[l] c) ∧
    (e < 0 → (∀ᶠ x in l, c x ≠ 0) → SlowIn l ω (fun x => (c x)⁻¹) →
      Tendsto (fun x => ‖f x‖) l atTop) := by
  refine ⟨fun he slow => ?_, fun he => ?_, fun he nonzero slow => ?_⟩
  · refine (termSize small slow h (half_pos he)).trans_tendsto ?_
    exact powerSmall small (show 0 < e - e / 2 by linarith)
  · subst he
    obtain ⟨δ, hδ, r, hr, ef⟩ := h
    have t : Tendsto (fun x => 1 + r x) l (𝓝 1) := by
      simpa only [add_zero] using (hr.trans_tendsto (powerSmall small hδ)).const_add (1:ℂ)
    refine isEquivalent_iff_exists_eq_mul.mpr ⟨fun x => 1 + r x, t, ?_⟩
    filter_upwards [ef] with x hx
    rw [hx, Real.rpow_zero, Complex.ofReal_one, mul_one, mul_comm (c x), Pi.mul_apply]
  · have inverse := limitGeneralizedIntegerPower small h (-1) (.inr nonzero)
    simp only [zpow_neg_one, Int.cast_neg, Int.cast_one, mul_neg, mul_one] at inverse
    have zero : Tendsto (fun x => (f x)⁻¹) l (𝓝 0) := by
      refine (termSize small slow inverse (half_pos (neg_pos.mpr he))).trans_tendsto ?_
      exact powerSmall small (show 0 < -e - -e / 2 by linarith)
    have near : Tendsto (fun x => ‖(f x)⁻¹‖) l (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_zero_iff_norm_tendsto_zero.mp zero, ?_⟩
      filter_upwards [generalizedTermNonzero small h nonzero] with x hx
      exact norm_pos_iff.mpr (inv_ne_zero hx)
    refine near.inv_tendsto_nhdsGT_zero.congr fun x => ?_
    simp only [Pi.inv_apply, norm_inv, inv_inv]

/-- A real function with a divergent term takes the sign of its coefficient. -/
theorem limitGeneralizedDirection (small : Tendsto ω l (𝓝[>] 0)) {u k : α → ℝ}
    (h : GeneralizedTerm l ω (fun x => (u x : ℂ)) (fun x => (k x : ℂ)) e) (he : e < 0)
    (slow : SlowIn l ω fun x => (k x : ℂ)⁻¹) :
    ((∀ᶠ x in l, 0 < k x) → Tendsto u l atTop) ∧
    ((∀ᶠ x in l, k x < 0) → Tendsto u l atBot) := by
  have large (nonzero : ∀ᶠ x in l, k x ≠ 0) : Tendsto (fun x => |u x|) l atTop := by
    refine ((limitGeneralizedLeadingTerm small h).2.2 he
      (nonzero.mono fun _ hx => Complex.ofReal_ne_zero.mpr hx) slow).congr fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨δ, hδ, r, hr, ef⟩ := h
  have t : Tendsto (fun x => (1 + r x).re) l (𝓝 1) := by
    have s := (hr.trans_tendsto (powerSmall small hδ)).const_add (1:ℂ)
    rw [add_zero] at s
    have p := (Complex.continuous_re.tendsto 1).comp s
    rwa [Complex.one_re] at p
  have real : ∀ᶠ x in l, 0 < (1 + r x).re ∧ u x = k x * ω x ^ e * (1 + r x).re := by
    filter_upwards [ef, t.eventually (lt_mem_nhds zero_lt_one)] with x hx pos
    refine ⟨pos, ?_⟩
    have hx' : (u x : ℂ) = ((k x * ω x ^ e : ℝ) : ℂ) * (1 + r x) := by
      rw [Complex.ofReal_mul]; exact hx
    have part := congrArg Complex.re hx'
    rwa [Complex.ofReal_re, Complex.re_ofReal_mul] at part
  constructor <;> intro sign
  · refine (large (sign.mono fun _ hx => hx.ne')).congr' ?_
    filter_upwards [sign, real, scalePositive small] with x hk hx pos
    refine abs_of_pos ?_
    rw [hx.2]
    exact mul_pos (mul_pos hk (Real.rpow_pos_of_pos pos e)) hx.1
  · refine (tendsto_neg_atTop_atBot.comp (large (sign.mono fun _ hx => hx.ne))).congr' ?_
    filter_upwards [sign, real, scalePositive small] with x hk hx pos
    have neg : u x < 0 := by
      rw [hx.2]
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos hk (Real.rpow_pos_of_pos pos e)) hx.1
    simp only [Function.comp_apply, abs_of_neg neg, neg_neg]
end Verin.Rules
