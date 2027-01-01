module
public import Verin.Rules.GruntzTerms
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Gruntz's comparison, stated for the scale `ω = exp G` with `G → -∞`.
A coefficient of a lower comparability class is one with
`log ‖c‖ / G → 0`. This is the only fact about classes the leading term
needs, and it is proved here to give slowness of both `c` and `1/c`. -/
@[expose] public section
namespace Verin.Rules
open Filter Topology Asymptotics

variable {α : Type*} {l : Filter α} {G : α → ℝ} {f c : α → ℂ} {e : ℝ}

theorem gruntzScale (scale : Tendsto G l atBot) :
    Tendsto (fun x => Real.exp (G x)) l (𝓝[>] 0) :=
  Real.tendsto_exp_atBot_nhdsGT.comp scale

/-- A nonzero coefficient of a lower class. Nothing is asked of its sign or
of a limit of its own. -/
theorem gruntzLowerClass (scale : Tendsto G l atBot) (nonzero : ∀ᶠ x in l, c x ≠ 0)
    (lower : Tendsto (fun x => Real.log ‖c x‖ / G x) l (𝓝 0)) :
    SlowIn l (fun x => Real.exp (G x)) c ∧
    SlowIn l (fun x => Real.exp (G x)) (fun x => (c x)⁻¹) := by
  have near {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ x in l, c x ≠ 0 ∧ |Real.log ‖c x‖| ≤ G x * -ε := by
    filter_upwards [nonzero, scale.eventually (eventually_lt_atBot 0),
      lower.eventually (Metric.ball_mem_nhds 0 hε)] with x hx neg ball
    refine ⟨hx, ?_⟩
    have b : |Real.log ‖c x‖ / G x| < ε := by
      rw [← Real.norm_eq_abs]; exact mem_ball_zero_iff.mp ball
    rw [abs_div, div_lt_iff₀ (abs_pos.mpr neg.ne), abs_of_neg neg] at b
    linarith
  constructor <;> intro ε hε <;> refine IsBigO.of_bound 1 ?_
  · filter_upwards [near hε] with x hx
    change ‖c x‖ ≤ 1 * ‖Real.exp (G x) ^ (-ε)‖
    rw [one_mul, ← Real.exp_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_log (norm_pos_iff.mpr hx.1)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans hx.2)
  · filter_upwards [near hε] with x hx
    change ‖(c x)⁻¹‖ ≤ 1 * ‖Real.exp (G x) ^ (-ε)‖
    rw [one_mul, ← Real.exp_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_inv,
      ← Real.exp_log (inv_pos.mpr (norm_pos_iff.mpr hx.1)), Real.log_inv]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans hx.2)

/-- One step of Gruntz's algorithm. The expansion in `ω = exp G` gives the
additive error; the coefficient must be nonzero and of a lower class. -/
theorem limitGruntz (scale : Tendsto G l atBot) (nonzero : ∀ᶠ x in l, c x ≠ 0)
    (lower : Tendsto (fun x => Real.log ‖c x‖ / G x) l (𝓝 0))
    (error : GeneralizedError l (fun x => Real.exp (G x)) f c e) :
    (∀ᶠ x in l, f x ≠ 0) ∧
    (0 < e → Tendsto f l (𝓝 0)) ∧
    (e = 0 → f ~[l] c) ∧
    (e < 0 → Tendsto (fun x => ‖f x‖) l atTop) := by
  have small := gruntzScale scale
  obtain ⟨slow, slow'⟩ := gruntzLowerClass scale nonzero lower
  have term := limitGeneralizedFromError small nonzero slow' error
  obtain ⟨zero, same, large⟩ := limitGeneralizedLeadingTerm small term
  exact ⟨generalizedTermNonzero small term nonzero, fun he => zero he slow, same,
    fun he => large he nonzero slow'⟩

/-- The real form: a divergent term has the sign of its coefficient. -/
theorem limitGruntzDirection {u k : α → ℝ} (scale : Tendsto G l atBot)
    (nonzero : ∀ᶠ x in l, k x ≠ 0)
    (lower : Tendsto (fun x => Real.log |k x| / G x) l (𝓝 0)) (he : e < 0)
    (error : GeneralizedError l (fun x => Real.exp (G x)) (fun x => (u x : ℂ))
      (fun x => (k x : ℂ)) e) :
    ((∀ᶠ x in l, 0 < k x) → Tendsto u l atTop) ∧
    ((∀ᶠ x in l, k x < 0) → Tendsto u l atBot) := by
  have small := gruntzScale scale
  have nonzero' : ∀ᶠ x in l, (k x : ℂ) ≠ 0 :=
    nonzero.mono fun _ hx => Complex.ofReal_ne_zero.mpr hx
  have lower' : Tendsto (fun x => Real.log ‖(k x : ℂ)‖ / G x) l (𝓝 0) :=
    lower.congr fun x => by rw [Complex.norm_real, Real.norm_eq_abs]
  have slow := (gruntzLowerClass scale nonzero' lower').2
  exact limitGeneralizedDirection small
    (limitGeneralizedFromError small nonzero' slow error) he slow

/-- Nothing but a positive-order bound: no coefficient is needed. -/
theorem limitGruntzVanishes {r : ℝ} (scale : Tendsto G l atBot) (hr : 0 < r)
    (bound : f =O[l] fun x => Real.exp (G x) ^ r) : Tendsto f l (𝓝 0) := by
  refine bound.trans_tendsto ?_
  have h := ((gruntzScale scale).mono_right nhdsWithin_le_nhds).rpow_const
    (p := r) (Or.inr hr.le)
  rwa [Real.zero_rpow hr.ne'] at h

/-- Every element of the most rapidly varying set is `ω^c` times a factor of a
lower class, where `c = lim h/G`. -/
theorem gruntzRewriteLower {h : α → ℝ} {c : ℝ} (scale : Tendsto G l atBot)
    (ratio : Tendsto (fun x => h x / G x) l (𝓝 c)) :
    Tendsto (fun x => Real.log ‖(Real.exp (h x - c * G x) : ℂ)‖ / G x) l (𝓝 0) := by
  have t := ratio.sub_const c
  rw [sub_self] at t
  refine t.congr' ?_
  filter_upwards [scale.eventually (eventually_lt_atBot 0)] with x neg
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp, sub_div,
    mul_div_cancel_right₀ _ neg.ne]

/-- "Moving up": replacing `y` by `exp y` changes no limit at `+∞`, including
infinite ones and nonexistence. -/
theorem gruntzMoveUp {Y : Type*} {F : ℝ → Y} {L : Filter Y} :
    Tendsto (fun y => F (Real.exp y)) atTop L ↔ Tendsto F atTop L :=
  Real.tendsto_comp_exp_atTop

/-- The paths `a + 1/y` and `a - 1/y` test exactly the one-sided limits. -/
theorem limitOneSidedPath {Y : Type*} {F : ℝ → Y} {L : Filter Y} (a : ℝ) :
    (Tendsto (fun y => F (a + y⁻¹)) atTop L ↔ Tendsto F (𝓝[>] a) L) ∧
    (Tendsto (fun y => F (a - y⁻¹)) atTop L ↔ Tendsto F (𝓝[<] a) L) := by
  have inv : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  refine ⟨⟨fun h => ?_, fun h => h.comp ?_⟩, ⟨fun h => ?_, fun h => h.comp ?_⟩⟩
  · have s : Tendsto (fun x => x - a) (𝓝[>] a) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have c : Tendsto (fun x => x - a) (𝓝 a) (𝓝 (a - a)) :=
          (continuous_id.sub continuous_const).tendsto a
        rw [sub_self] at c
        exact c.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.mpr hx
    refine (h.comp (tendsto_inv_nhdsGT_zero.comp s)).congr fun x => ?_
    simp only [Function.comp_apply, inv_inv, add_sub_cancel]
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have c := inv.const_add a
      rwa [add_zero] at c
    · filter_upwards [eventually_gt_atTop 0] with y hy
      exact lt_add_of_pos_right a (inv_pos.mpr hy)
  · have s : Tendsto (fun x => a - x) (𝓝[<] a) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have c : Tendsto (fun x => a - x) (𝓝 a) (𝓝 (a - a)) :=
          (continuous_const.sub continuous_id).tendsto a
        rw [sub_self] at c
        exact c.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.mpr hx
    refine (h.comp (tendsto_inv_nhdsGT_zero.comp s)).congr fun x => ?_
    simp only [Function.comp_apply, inv_inv, sub_sub_cancel]
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have c := inv.const_sub a
      rwa [sub_zero] at c
    · filter_upwards [eventually_gt_atTop 0] with y hy
      exact sub_lt_self a (inv_pos.mpr hy)

/-- Growth of a logarithm, a power, and an exponential, for a real exponent
of either sign and any power of the logarithm. -/
theorem limitGrowth (n p : ℝ) {q k : ℝ} (hq : 0 < q) (hk : 0 < k) :
    (fun x : ℝ => Real.log x ^ n) =o[atTop] (fun x => x ^ q) ∧
    (fun x : ℝ => x ^ p) =o[atTop] (fun x => Real.exp (k * x)) :=
  ⟨isLittleO_log_rpow_rpow_atTop n hq, isLittleO_rpow_exp_pos_mul_atTop p hk⟩
end Verin.Rules
