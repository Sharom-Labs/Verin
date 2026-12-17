module
public import Cedar.Rules.SeriesBranches

/-! Limits of evaluated expressions. Local guards must hold on the approach,
not just at its endpoint. The point itself need not be in the domain. -/
public section
namespace Cedar.Rules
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
