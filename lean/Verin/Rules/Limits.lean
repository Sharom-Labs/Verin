module
public import Verin.Rules.SeriesBranches

/-! Limits of evaluated expressions. Local guards must hold on the approach,
not just at its endpoint. The point itself need not be in the domain. -/
public section
namespace Verin.Rules
open Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem limitContinuous {f : X → Y} {a : X} (h : ContinuousAt f a) :
    Tendsto f (𝓝[≠] a) (𝓝 (f a)) := h.tendsto.mono_left nhdsWithin_le_nhds

theorem limitContinuousWithin {f : X → Y} {a : X} {s : Set X}
    (h : ContinuousAt f a) : Tendsto f (𝓝[s] a) (𝓝 (f a)) :=
  h.tendsto.mono_left nhdsWithin_le_nhds

/-- Return the nearby nonzero obligations alongside continuity. -/
theorem limitSlitPlane {u w : X → ℂ} {a : X} (hu : ContinuousAt u a)
    (hw : ContinuousAt w a) (cut : u a ∈ Complex.slitPlane) :
    (∀ᶠ x in 𝓝 a, u x ≠ 0) ∧ ContinuousAt (fun x => Complex.log (u x)) a ∧
    ContinuousAt (fun x => u x ^ w x) a :=
  ⟨hu.eventually_ne (Complex.slitPlane_ne_zero cut), hu.clog cut, hu.cpow hw cut⟩

theorem limitRealPath {u w : ℝ → ℂ} {a : ℝ} (hu : ContinuousAt u a)
    (hw : ContinuousAt w a) (real : ∀ᶠ t in 𝓝 a, (u t).im = 0) (nz : u a ≠ 0) :
    (∀ᶠ t in 𝓝 a, u t ≠ 0) ∧ Tendsto (fun t => Complex.log (u t)) (𝓝[≠] a)
      (𝓝 (Complex.log (u a))) ∧ Tendsto (fun t => u t ^ w t) (𝓝[≠] a) (𝓝 (u a ^ w a)) := by
  obtain ⟨l,p⟩ := seriesRealPath hu hw real nz
  exact ⟨hu.eventually_ne nz, limitContinuous l, limitContinuous p⟩

/-- The upper lip includes paths lying on the negative real axis. -/
theorem limitCut {α : Type*} {l : Filter α} {u w : α → ℂ} {z b : ℂ}
    (hu : Tendsto u l (𝓝 z)) (hw : Tendsto w l (𝓝 b)) (neg : z.re < 0) (real : z.im = 0) :
    (∀ᶠ t in l, u t ≠ 0) ∧
    ((∀ᶠ t in l, 0 ≤ (u t).im) → Tendsto (fun t => Complex.log (u t)) l (𝓝 z.log) ∧
      Tendsto (fun t => u t ^ w t) l (𝓝 (z ^ b))) ∧
    ((∀ᶠ t in l, (u t).im < 0) →
      let v := (Real.log ‖z‖ : ℂ) - Real.pi * Complex.I
      Tendsto (fun t => Complex.log (u t)) l (𝓝 v) ∧
      Tendsto (fun t => u t ^ w t) l (𝓝 (Complex.exp (b * v)))) := by
  have nz : z ≠ 0 := fun e => by simp [e] at neg
  have near := hu.eventually (eventually_ne_nhds nz)
  have power {v : ℂ} (h : Tendsto (fun t => Complex.log (u t)) l (𝓝 v)) :
      Tendsto (fun t => u t ^ w t) l (𝓝 (Complex.exp (b * v))) := by
    refine (hw.mul h).cexp.congr' ?_
    filter_upwards [near] with t ht using (seriesPowerAsExponential ht _).symm
  refine ⟨near, fun up => ?_, fun down => ?_⟩
  · have h := (Complex.continuousWithinAt_log_of_re_neg_of_im_zero neg real).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu,up⟩)
    exact ⟨h, by rw [seriesPowerAsExponential nz]; exact power h⟩
  · have h := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero neg real).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu,down⟩)
    exact ⟨h,power h⟩

omit [TopologicalSpace Y] in
/-- Includes extended-real targets. Equal real sides do not suffice for a
complex source. -/
theorem limitTwoSided {f : ℝ → Y} {a : ℝ} {L : Filter Y} :
    Tendsto f (𝓝[≠] a) L ↔ Tendsto f (𝓝[<] a) L ∧ Tendsto f (𝓝[>] a) L := by
  rw [← nhdsLT_sup_nhdsGT, tendsto_sup]

theorem limitDifferentSides [T2Space Y] {f : ℝ → Y} {a : ℝ} {l r : Y}
    (hl : Tendsto f (𝓝[<] a) (𝓝 l)) (hr : Tendsto f (𝓝[>] a) (𝓝 r)) (hne : l ≠ r) :
    ¬ ∃ y, Tendsto f (𝓝[≠] a) (𝓝 y) := by
  rintro ⟨y,h⟩
  obtain ⟨p,q⟩ := limitTwoSided.mp h
  exact hne ((tendsto_nhds_unique hl p).trans (tendsto_nhds_unique q hr))

/-- `P` includes the original domain implication if a branch is omitted. -/
theorem limitCases {P : ℝ → Prop} (pos : ∀ a, 0 < a → P a) (zero : P 0)
    (neg : ∀ a, a < 0 → P a) (a : ℝ) : P a := by
  rcases lt_trichotomy 0 a with h|rfl|h
  · exact pos a h
  · exact zero
  · exact neg a h

/-- Rust stores the signed logarithm G of ω, not its negation. -/
theorem gruntzRewrite (h c G : ℝ) :
    Real.exp h = Real.exp (h - c * G) * Real.exp G ^ c := by
  rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring

theorem gruntzRewriteNeg (h c G : ℝ) :
    Real.exp h = Real.exp (h - c * G) * Real.exp (-G) ^ (-c) := by
  rw [← Real.exp_mul, neg_mul_neg, ← Real.exp_add]; congr 1; ring

/-- Divide through by the denominator's highest power. The normalized
polynomials P and Q are continuous at zero. Their values there are the
leading coefficients (zero for a numerator of smaller degree). -/
theorem limitRational {l : Filter ℝ} (inv : Tendsto (fun x => x⁻¹) l (𝓝 0))
    (nz : ∀ᶠ x in l, x ≠ 0) (d : ℕ) (P Q : ℝ → ℝ) {p q : ℝ → ℝ} {r : ℝ}
    (hp : ContinuousAt P 0) (hq : ContinuousAt Q 0) (hn : Q 0 ≠ 0)
    (a : ∀ x : ℝ, x ≠ 0 → p x * (x⁻¹)^d = P x⁻¹)
    (b : ∀ x : ℝ, x ≠ 0 → q x * (x⁻¹)^d = Q x⁻¹) (value : P 0 / Q 0 = r) :
    (∀ᶠ x in l, q x ≠ 0) ∧ Tendsto (fun x => p x / q x) l (𝓝 r) := by
  have B := hq.tendsto.comp inv
  constructor
  · filter_upwards [nz,B.eventually (eventually_ne_nhds hn)] with x hx h
    exact fun e => h (by simp [← b x hx, e])
  · rw [← value]
    refine ((hp.tendsto.comp inv).div B hn).congr' ?_
    filter_upwards [nz] with x hx
    change P x⁻¹ / Q x⁻¹ = p x / q x
    rw [← a x hx, ← b x hx]
    exact mul_div_mul_right _ _ (pow_ne_zero _ (inv_ne_zero hx))

/-- The real axis through a complex centre is a test path, never a
sufficient condition for convergence on the punctured disk. -/
theorem limitComplexRestriction {a : ℂ} {f : ℂ → Y} {y : Y}
    (h : Tendsto f (𝓝[≠] a) (𝓝 y)) :
    Tendsto (fun t : ℝ => f (a + t)) (𝓝[≠] 0) (𝓝 y) := by
  apply h.comp (f := fun t : ℝ => a + t)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using limitContinuous (a := 0) (f := fun t : ℝ => a + t) (by fun_prop)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using (show t ≠ 0 from ht)

/-- On either side of a negative real point the argument stays on the
upper lip. In particular log(−1) tends to +πi from both real sides. -/
theorem limitNegativeRealLog {a : ℝ} (ha : a < 0) :
    Tendsto (fun x : ℝ => Complex.log x) (𝓝[<] a) (𝓝 (Complex.log a)) ∧
    Tendsto (fun x : ℝ => Complex.log x) (𝓝[>] a) (𝓝 (Complex.log a)) := by
  exact limitTwoSided.mp (limitRealPath Complex.continuous_ofReal.continuousAt
    (continuousAt_const (y := (1:ℂ))) (by simp) (Complex.ofReal_ne_zero.mpr ha.ne)).2.1

/-- Dividing through by a continuous denominator requires the guard to
hold on an entire neighbourhood, including the point of substitution. -/
theorem limitContinuousQuotient {u v : X → ℂ} {a : X} (hu : ContinuousAt u a)
    (hv : ContinuousAt v a) (nz : v a ≠ 0) :
    (∀ᶠ t in 𝓝 a, v t ≠ 0) ∧ Tendsto (fun t => u t / v t) (𝓝[≠] a) (𝓝 (u a / v a)) :=
  ⟨hv.eventually_ne nz, limitContinuous (hu.div hv nz)⟩

/-- A uniformly bounded factor does not change convergence to zero. -/
theorem limitBoundedProduct {α : Type*} {l : Filter α} {a b : α → ℂ} {M : ℝ}
    (small : Tendsto a l (𝓝 0)) (bound : ∀ᶠ x in l, ‖b x‖ ≤ M) :
    Tendsto (fun x => a x * b x) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (tendsto_zero_iff_norm_tendsto_zero.mp small).mul_const M
  rw [zero_mul] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [bound] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
