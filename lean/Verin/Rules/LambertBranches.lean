module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity
public import Verin.Rules.LambertValues

/-! The two real branches of Lambert W as functions: their exact domains,
the equation they solve, that together they give every real solution, their
monotonicity, derivative, and limits.

`realLambertWValue` is the value with its definedness. The function
`realLambertW` is its total extension by zero, used only where a value is
known to exist; no theorem below speaks about it off the domain. -/
@[expose] public section
namespace Verin.Rules
open Filter Real Set
open scoped Topology

/-! ### Domains and the defining equation -/

private theorem continuousLambertForward : Continuous lambertForward :=
  continuous_id.mul Real.continuous_exp

theorem lambertForwardMinusOne : lambertForward (-1) = -exp (-1) := by
  rw [lambertForward, neg_one_mul]

/-- `-1/e` is the least value of `w * exp w`. -/
theorem lambertForwardLowerBound (w : ℝ) : -exp (-1) ≤ lambertForward w := by
  rw [← lambertForwardMinusOne]
  rcases le_total (-1) w with h | h
  · exact lambertPrincipalBracket.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 h) h
  · exact lambertLowerBracket.antitoneOn (mem_Iic.2 h) (mem_Iic.2 le_rfl) h

theorem lambertForwardNegative {w : ℝ} (h : w ≤ -1) : lambertForward w < 0 :=
  mul_neg_of_neg_of_pos (by linarith) (exp_pos w)

private theorem principalSolvable {z : ℝ} (hz : -exp (-1) ≤ z) :
    ∃ w ∈ Ici (-1 : ℝ), lambertForward w = z := by
  have hb : 0 ≤ max z 0 := le_max_right _ _
  have hle : z ≤ lambertForward (max z 0) := by
    have h := mul_le_mul_of_nonneg_left (Real.one_le_exp hb) hb
    rw [mul_one] at h
    exact (le_max_left z 0).trans h
  have hi := intermediate_value_Icc (by linarith : (-1 : ℝ) ≤ max z 0)
    continuousLambertForward.continuousOn
  obtain ⟨w, hw, he⟩ := hi ⟨by rw [lambertForwardMinusOne]; exact hz, hle⟩
  exact ⟨w, mem_Ici.2 hw.1, he⟩

private theorem lowerSolvable {z : ℝ} (hz : -exp (-1) ≤ z) (hn : z < 0) :
    ∃ w ∈ Iic (-1 : ℝ), lambertForward w = z := by
  have ht := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  simp only [pow_one] at ht
  obtain ⟨t, h1, h2⟩ := ((ht.eventually (gt_mem_nhds (neg_pos.2 hn))).and
    (eventually_ge_atTop (1 : ℝ))).exists
  have hle : z ≤ lambertForward (-t) := by
    rw [lambertForward, neg_mul]
    linarith
  have hi := intermediate_value_Icc' (neg_le_neg h2)
    continuousLambertForward.continuousOn
  obtain ⟨w, hw, he⟩ := hi ⟨by rw [lambertForwardMinusOne]; exact hz, hle⟩
  exact ⟨w, mem_Iic.2 hw.2, he⟩

private theorem lambertInverseIff {s : Set ℝ} (hinj : InjOn lambertForward s) (z w : ℝ) :
    lambertInverse s z = some w ↔ w ∈ s ∧ lambertForward w = z := by
  classical
  unfold lambertInverse
  by_cases h : ∃ u ∈ s, lambertForward u = z
  · rw [dite_eq_left h, Option.some.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    · rintro ⟨hw, he⟩
      exact hinj h.choose_spec.1 hw (h.choose_spec.2.trans he.symm)
  · rw [dite_eq_right h]
    constructor
    · intro hc
      cases hc
    · rintro ⟨hw, he⟩
      exact (h ⟨w, hw, he⟩).elim

/-- The principal value is the solution that is at least `-1`. -/
theorem lambertPrincipalIff (z w : ℝ) :
    realLambertWValue 0 z = some w ↔ -1 ≤ w ∧ w * exp w = z := by
  have h := lambertInverseIff lambertPrincipalBracket.injOn z w
  simpa [realLambertWValue, lambertForward] using h

/-- The value of the lower branch is the solution that is at most `-1`. -/
theorem lambertLowerIff (z w : ℝ) :
    realLambertWValue (-1) z = some w ↔ w ≤ -1 ∧ w * exp w = z := by
  have h := lambertInverseIff lambertLowerBracket.injOn z w
  simpa [realLambertWValue, lambertForward] using h

/-- The principal branch is real exactly from `-1/e` on. -/
theorem lambertPrincipalDomain (z : ℝ) :
    (∃ w, realLambertWValue 0 z = some w) ↔ -exp (-1) ≤ z := by
  constructor
  · rintro ⟨w, hw⟩
    rw [← ((lambertPrincipalIff z w).1 hw).2]
    exact lambertForwardLowerBound w
  · intro hz
    obtain ⟨w, hw, he⟩ := principalSolvable hz
    exact ⟨w, (lambertPrincipalIff z w).2 ⟨hw, he⟩⟩

/-- The lower branch is real exactly from `-1/e` up to, but not at, zero. -/
theorem lambertLowerDomain (z : ℝ) :
    (∃ w, realLambertWValue (-1) z = some w) ↔ -exp (-1) ≤ z ∧ z < 0 := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨h1, h2⟩ := (lambertLowerIff z w).1 hw
    rw [← h2]
    exact ⟨lambertForwardLowerBound w, lambertForwardNegative h1⟩
  · rintro ⟨hz, hn⟩
    obtain ⟨w, hw, he⟩ := lowerSolvable hz hn
    exact ⟨w, (lambertLowerIff z w).2 ⟨hw, he⟩⟩

/-- All real solutions of `w * exp w = z`, for every real `z`: the values of
the two branches where they are defined, and nothing else. -/
theorem lambertRealSolutions (z w : ℝ) : w * exp w = z ↔
    realLambertWValue 0 z = some w ∨ realLambertWValue (-1) z = some w := by
  rw [lambertPrincipalIff, lambertLowerIff]
  constructor
  · intro h
    rcases le_total (-1) w with hw | hw
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw, h⟩
  · rintro (h | h) <;> exact h.2

/-- For negative `z` above `-1/e` the two solutions differ. -/
theorem lambertBranchesDistinct {z w₀ w₁ : ℝ} (hz : -exp (-1) < z)
    (h0 : realLambertWValue 0 z = some w₀) (h1 : realLambertWValue (-1) z = some w₁) :
    w₁ < -1 ∧ -1 < w₀ := by
  obtain ⟨a0, b0⟩ := (lambertPrincipalIff z w₀).1 h0
  obtain ⟨a1, b1⟩ := (lambertLowerIff z w₁).1 h1
  constructor
  · refine lt_of_le_of_ne a1 fun h => hz.ne ?_
    rw [← b1, h, neg_one_mul]
  · refine lt_of_le_of_ne a0 fun h => hz.ne ?_
    rw [← b0, ← h, neg_one_mul]

/-! ### The branches as functions on their domains -/

noncomputable def realLambertW (k : ℤ) (z : ℝ) : ℝ := (realLambertWValue k z).getD 0

theorem realLambertWPrincipalSpec {z : ℝ} (hz : -exp (-1) ≤ z) :
    realLambertWValue 0 z = some (realLambertW 0 z) ∧ -1 ≤ realLambertW 0 z ∧
      realLambertW 0 z * exp (realLambertW 0 z) = z := by
  obtain ⟨w, hw⟩ := (lambertPrincipalDomain z).2 hz
  have he : realLambertW 0 z = w := by rw [realLambertW, hw, Option.getD_some]
  rw [he]
  exact ⟨hw, (lambertPrincipalIff z w).1 hw⟩

theorem realLambertWLowerSpec {z : ℝ} (hz : -exp (-1) ≤ z) (hn : z < 0) :
    realLambertWValue (-1) z = some (realLambertW (-1) z) ∧ realLambertW (-1) z ≤ -1 ∧
      realLambertW (-1) z * exp (realLambertW (-1) z) = z := by
  obtain ⟨w, hw⟩ := (lambertLowerDomain z).2 ⟨hz, hn⟩
  have he : realLambertW (-1) z = w := by rw [realLambertW, hw, Option.getD_some]
  rw [he]
  exact ⟨hw, (lambertLowerIff z w).1 hw⟩

/-- `W₀ (w exp w) = w` for `w` at least `-1`. -/
theorem realLambertWPrincipalInverse {w : ℝ} (hw : -1 ≤ w) :
    realLambertW 0 (w * exp w) = w := by
  rw [realLambertW, (lambertPrincipalIff (w * exp w) w).2 ⟨hw, rfl⟩, Option.getD_some]

/-- `W₋₁ (w exp w) = w` for `w` at most `-1`. -/
theorem realLambertWLowerInverse {w : ℝ} (hw : w ≤ -1) :
    realLambertW (-1) (w * exp w) = w := by
  rw [realLambertW, (lambertLowerIff (w * exp w) w).2 ⟨hw, rfl⟩, Option.getD_some]

theorem realLambertWPrincipalStrictMono : StrictMonoOn (realLambertW 0) (Ici (-exp (-1))) := by
  intro x hx y hy hxy
  obtain ⟨-, hx1, hx2⟩ := realLambertWPrincipalSpec (mem_Ici.1 hx)
  obtain ⟨-, hy1, hy2⟩ := realLambertWPrincipalSpec (mem_Ici.1 hy)
  refine (lambertPrincipalBracket.lt_iff_lt (mem_Ici.2 hx1) (mem_Ici.2 hy1)).1 ?_
  rw [lambertForward, lambertForward, hx2, hy2]
  exact hxy

theorem realLambertWLowerStrictAnti :
    StrictAntiOn (realLambertW (-1)) (Ico (-exp (-1)) 0) := by
  intro x hx y hy hxy
  obtain ⟨-, hx1, hx2⟩ := realLambertWLowerSpec hx.1 hx.2
  obtain ⟨-, hy1, hy2⟩ := realLambertWLowerSpec hy.1 hy.2
  refine (lambertLowerBracket.lt_iff_gt (mem_Iic.2 hx1) (mem_Iic.2 hy1)).1 ?_
  rw [lambertForward, lambertForward, hx2, hy2]
  exact hxy

/-! ### Derivatives on the open domains -/

private theorem minusOneLt {z : ℝ} (hz : -exp (-1) < z) : -1 < realLambertW 0 z := by
  obtain ⟨-, h1, h2⟩ := realLambertWPrincipalSpec hz.le
  refine lt_of_le_of_ne h1 fun h => hz.ne ?_
  rw [← h2, ← h, neg_one_mul]

private theorem ltMinusOne {z : ℝ} (hz : -exp (-1) < z) (hn : z < 0) :
    realLambertW (-1) z < -1 := by
  obtain ⟨-, h1, h2⟩ := realLambertWLowerSpec hz.le hn
  refine lt_of_le_of_ne h1 fun h => hz.ne ?_
  rw [← h2, h, neg_one_mul]

private theorem continuousAtPrincipal {z : ℝ} (hz : -exp (-1) < z) :
    ContinuousAt (realLambertW 0) z := by
  refine continuousAt_of_monotoneOn_of_image_mem_nhds
    realLambertWPrincipalStrictMono.monotoneOn (Ici_mem_nhds hz) ?_
  refine mem_of_superset (Ici_mem_nhds (minusOneLt hz)) fun w hw => ?_
  exact ⟨w * exp w, mem_Ici.2 (lambertForwardLowerBound w),
    realLambertWPrincipalInverse (mem_Ici.1 hw)⟩

private theorem continuousAtLower {z : ℝ} (hz : -exp (-1) < z) (hn : z < 0) :
    ContinuousAt (realLambertW (-1)) z := by
  have hc : ContinuousAt (fun t => -realLambertW (-1) t) z := by
    refine continuousAt_of_monotoneOn_of_image_mem_nhds (s := Ico (-exp (-1)) 0)
      (fun x hx y hy hxy => neg_le_neg (realLambertWLowerStrictAnti.antitoneOn hx hy hxy))
      (mem_of_superset (Ioo_mem_nhds hz hn) Ioo_subset_Ico_self) ?_
    have hl : (1 : ℝ) < -realLambertW (-1) z := by linarith [ltMinusOne hz hn]
    refine mem_of_superset (Ici_mem_nhds hl) fun w hw => ?_
    have hw' : -w ≤ -1 := neg_le_neg (mem_Ici.1 hw)
    refine ⟨-w * exp (-w), ⟨lambertForwardLowerBound (-w), lambertForwardNegative hw'⟩, ?_⟩
    change -realLambertW (-1) (-w * exp (-w)) = w
    rw [realLambertWLowerInverse hw', neg_neg]
  exact hc.neg.congr (Eventually.of_forall fun t => neg_neg (realLambertW (-1) t))

/-- The derivative of the principal branch, on the whole open domain. It has
no exception at zero. -/
theorem hasDerivAtLambertPrincipal {z : ℝ} (hz : -exp (-1) < z) :
    HasDerivAt (realLambertW 0) (exp (-realLambertW 0 z) / (1 + realLambertW 0 z)) z := by
  refine derivativeLambertW (continuousAtPrincipal hz) (minusOneLt hz).ne' ?_
  filter_upwards [Ioi_mem_nhds hz] with u hu
  exact (realLambertWPrincipalSpec (mem_Ioi.1 hu).le).2.2

/-- The derivative of the lower branch, on the whole open domain. -/
theorem hasDerivAtLambertLower {z : ℝ} (hz : -exp (-1) < z) (hn : z < 0) :
    HasDerivAt (realLambertW (-1))
      (exp (-realLambertW (-1) z) / (1 + realLambertW (-1) z)) z := by
  refine derivativeLambertW (continuousAtLower hz hn) (ltMinusOne hz hn).ne ?_
  filter_upwards [Ioo_mem_nhds hz hn] with u hu
  exact (realLambertWLowerSpec hu.1.le hu.2).2.2

/-- Away from zero the derivative is `W z / (z (1 + W z))`. At zero that
quotient is undefined although the derivative is one. At `w = -1`, where the
branches meet, there is no derivative. -/
theorem lambertDerivativeQuotient {w z : ℝ} (h : w * exp w = z) (hz : z ≠ 0) (_hw : w ≠ -1) :
    exp (-w) / (1 + w) = w / (z * (1 + w)) := by
  have hw : w ≠ 0 := by
    rintro rfl
    exact hz (by rw [← h, zero_mul])
  have he : exp (-w) = w / z := by
    rw [← h, exp_neg, div_mul_cancel_left₀ hw]
  rw [he, div_div]

/-! ### Values and limits -/

theorem realLambertWZero : realLambertW 0 0 = 0 := by
  have h := realLambertWPrincipalInverse (w := 0) (by norm_num)
  rwa [zero_mul] at h

theorem realLambertWExpOne : realLambertW 0 (exp 1) = 1 := by
  have h := realLambertWPrincipalInverse (w := 1) (by norm_num)
  rwa [one_mul] at h

/-- The two branches meet at `-1/e`. -/
theorem realLambertWMeet : realLambertW 0 (-exp (-1)) = -1 ∧
    realLambertW (-1) (-exp (-1)) = -1 := by
  have h0 := realLambertWPrincipalInverse (w := -1) le_rfl
  have h1 := realLambertWLowerInverse (w := -1) le_rfl
  rw [neg_one_mul] at h0 h1
  exact ⟨h0, h1⟩

/-- For positive arguments the logarithm of the equation holds. -/
theorem lambertPrincipalLog {z : ℝ} (hz : 0 < z) :
    0 < realLambertW 0 z ∧ log (realLambertW 0 z) = log z - realLambertW 0 z := by
  have hd : -exp (-1) ≤ z := (neg_nonpos.2 (exp_pos _).le).trans hz.le
  obtain ⟨-, -, h⟩ := realLambertWPrincipalSpec hd
  have hp : 0 < realLambertW 0 z := by
    refine pos_of_mul_pos_left ?_ (exp_pos (realLambertW 0 z)).le
    rw [h]
    exact hz
  refine ⟨hp, ?_⟩
  have hl := congrArg log h
  rw [log_mul hp.ne' (exp_pos _).ne', log_exp] at hl
  linarith

theorem lambertPrincipalAtTop : Tendsto (realLambertW 0) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hm : (-1 : ℝ) ≤ max b (-1) := le_max_right _ _
  filter_upwards [eventually_ge_atTop (lambertForward (max b (-1)))] with z hz
  have hb := lambertForwardLowerBound (max b (-1))
  have h := realLambertWPrincipalStrictMono.monotoneOn (mem_Ici.2 hb)
    (mem_Ici.2 (hb.trans hz)) hz
  rw [lambertForward, realLambertWPrincipalInverse hm] at h
  exact (le_max_left _ _).trans h

/-- The lower branch decreases without bound as its argument rises to zero. -/
theorem lambertLowerAtZero : Tendsto (realLambertW (-1)) (𝓝[<] 0) atBot := by
  refine tendsto_atBot.2 fun b => ?_
  have hm : min b (-1) ≤ (-1 : ℝ) := min_le_right _ _
  have hn := lambertForwardNegative hm
  filter_upwards [Ioo_mem_nhdsLT hn] with z hz
  have hb := lambertForwardLowerBound (min b (-1))
  have h := realLambertWLowerStrictAnti.antitoneOn
    ⟨hb, hn⟩ ⟨hb.trans hz.1.le, hz.2⟩ hz.1.le
  rw [lambertForward, realLambertWLowerInverse hm] at h
  exact h.trans (min_le_left _ _)

end Verin.Rules
