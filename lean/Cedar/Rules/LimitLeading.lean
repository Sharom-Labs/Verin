module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Ring

/-! Puiseux/log leading terms on the positive local coordinate. The
remainder is relative to the monomial, not merely bounded by it. -/
public section
namespace Cedar.Rules
open Filter Topology Asymptotics

noncomputable def limitScale (e : ℝ) (k : ℕ) (t : ℝ) := t ^ e * |Real.log t| ^ k

private theorem scaleSmall {e : ℝ} (he : 0 < e) (k : ℕ) :
    Tendsto (limitScale e k) (𝓝[>] 0) (𝓝 0) := by
  refine (isLittleO_abs_log_rpow_rpow_nhdsGT_zero k (neg_lt_zero.mpr he)).tendsto_div_nhds_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp [limitScale, Real.rpow_neg ht.le, div_eq_mul_inv, mul_comm]

private theorem scaleLarge {e : ℝ} {k : ℕ} (he : e < 0 ∨ e = 0 ∧ k ≠ 0) :
    Tendsto (limitScale e k) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun t => |Real.log t|) (𝓝[>] 0) atTop :=
    tendsto_atTop_mono (fun t => neg_le_abs _) (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  unfold limitScale
  rcases he with he|⟨rfl,hk⟩
  · by_cases hk : k = 0
    · simpa [limitScale,hk] using tendsto_rpow_neg_nhdsGT_zero he
    exact (tendsto_rpow_neg_nhdsGT_zero he).atTop_mul_atTop₀ ((tendsto_pow_atTop hk).comp h)
  · simpa [limitScale, Function.comp_def] using (tendsto_pow_atTop hk).comp h

/-- Dividing by a positive scale puts the parity of the top log power
in the coefficient. No restriction on the sign of the error is needed. -/
theorem limitLeadingTerm {f : ℝ → ℝ} {c e : ℝ} {k : ℕ}
    (err : (fun t => f t - c * t ^ e * Real.log t ^ k) =o[𝓝[>] 0]
      (fun t => t ^ e * Real.log t ^ k)) :
    (0 < e → Tendsto f (𝓝[>] 0) (𝓝 0)) ∧
    (e = 0 → k = 0 → Tendsto f (𝓝[>] 0) (𝓝 c)) ∧
    ((e < 0 ∨ e = 0 ∧ k ≠ 0) → c ≠ 0 →
      (0 < c * (-1)^k ∧ Tendsto f (𝓝[>] 0) atTop) ∨
      (c * (-1)^k < 0 ∧ Tendsto f (𝓝[>] 0) atBot)) := by
  have scaled : (fun t => f t - c * t ^ e * Real.log t ^ k) =o[𝓝[>] 0] limitScale e k := by
    refine err.norm_right.congr' .rfl ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    simp [limitScale, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht e)]
  let d := c * (-1)^k
  let q := fun t => (f t - c * t ^ e * Real.log t ^ k) / limitScale e k t + d
  have hq : Tendsto q (𝓝[>] 0) (𝓝 d) := by
    simpa [q] using scaled.tendsto_div_nhds_zero.add_const d
  have eq : (fun t => q t * limitScale e k t) =ᶠ[𝓝[>] 0] f := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht h1
    change 0 < t at ht
    have hn := Real.log_neg ht h1
    have nz : limitScale e k t ≠ 0 := mul_ne_zero (Real.rpow_pos_of_pos ht _).ne'
      (pow_ne_zero _ (abs_ne_zero.mpr hn.ne))
    dsimp [q]
    rw [add_mul, div_mul_cancel₀ _ nz, limitScale, abs_of_neg hn, show (-Real.log t) = (-1) * Real.log t by ring, mul_pow]
    dsimp [d]; ring_nf
    rw [mul_comm k, pow_mul, neg_one_sq, one_pow]; ring
  refine ⟨fun he => ?_, fun he hk => ?_, fun he hc => ?_⟩
  · simpa using (hq.mul (scaleSmall he k)).congr' eq
  · subst e; subst k
    simpa [d, limitScale] using (hq.mul (show Tendsto (limitScale 0 0) (𝓝[>] 0) (𝓝 1) by
      unfold limitScale; simp)).congr' eq
  · have hd : d ≠ 0 := mul_ne_zero hc (pow_ne_zero _ (by norm_num))
    rcases hd.lt_or_gt with hn|hp
    · exact .inr ⟨hn, (hq.neg_mul_atTop hn (scaleLarge he)).congr' eq⟩
    · exact .inl ⟨hp, (hq.pos_mul_atTop hp (scaleLarge he)).congr' eq⟩

/-- Pull a result back from the local coordinate t = 1/x or t = −1/x. -/
theorem limitAtInfinity {Y : Type*} {f : ℝ → Y} {L : Filter Y} :
    (Tendsto (fun t => f t⁻¹) (𝓝[>] 0) L → Tendsto f atTop L) ∧
    (Tendsto (fun t => f (-t⁻¹)) (𝓝[>] 0) L → Tendsto f atBot L) := by
  constructor <;> intro h
  · simpa [Function.comp_def] using h.comp tendsto_inv_atTop_nhdsGT_zero
  · simpa [Function.comp_def] using h.comp (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_neg_atBot_atTop)

/-- No nonzero term before a strictly positive remainder order. -/
theorem limitVanishes {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {e : ℝ} {k : ℕ}
    (he : 0 < e) (err : f =O[𝓝[>] 0] limitScale e k) : Tendsto f (𝓝[>] 0) (𝓝 0) :=
  err.trans_tendsto (scaleSmall he k)

/-- A pole with no real direction: the modulus tends to infinity. `g`
is the monomial on the actual path (which may be a punctured disk). -/
theorem limitComplexInfinity {α : Type*} {l : Filter α} {f g : α → ℂ} {c : ℂ}
    (hc : c ≠ 0) (hg : Tendsto (fun t => ‖g t‖) l atTop)
    (err : (fun t => f t - c * g t) =o[l] g) : Tendsto (fun t => ‖f t‖) l atTop := by
  have q : Tendsto (fun t => (f t - c * g t) / g t + c) l (𝓝 c) := by
    simpa using err.tendsto_div_nhds_zero.add_const c
  refine (q.norm.pos_mul_atTop (norm_pos_iff.mpr hc) hg).congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with t ht
  rw [← norm_mul, add_mul, div_mul_cancel₀ _ (norm_pos_iff.mp ht), sub_add_cancel]
