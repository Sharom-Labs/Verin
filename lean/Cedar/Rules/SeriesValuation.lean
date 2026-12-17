module
public import Cedar.Rules.SeriesRemainders
import all Cedar.Rules.SeriesRemainders
public import Cedar.Rules.LimitLeading

/-! A certificate factors the error, not just the input. Removing a
possibly fractional pole and logarithm leaves an ordinary analytic jet.
The identity is required on the actual approach, with all guards proved. -/
public section
namespace Cedar.Rules
open Filter Topology Complex Asymptotics

@[expose] def SeriesZeros (f : ℂ → ℂ) (n : ℕ) := ∀ k < n, iteratedDeriv k f 0 = 0

variable {α : Type*} {l : Filter α} {t : α → ℂ} {A F : ℂ → ℂ}

theorem seriesWeighted {n k : ℕ} {p r : ℝ} (ht : Tendsto t l (𝓝[≠] 0))
    (ha : AnalyticAt ℂ A 0) (zeros : SeriesZeros A n) (order : r ≤ (n:ℝ) + p)
    (identity : ∀ᶠ x in l, F (t x) = A (t x) * (t x) ^ (p:ℂ) * log (t x) ^ k) :
    (fun x => F (t x)) =O[l] (fun x => ‖t x‖ ^ r * ‖log (t x)‖ ^ k) := by
  have h : (fun x => A (t x)) =O[l] (fun x => ‖t x‖^n) := by
    refine (seriesAlong (seriesRemainder ha n) (ht.mono_right nhdsWithin_le_nhds)).congr ?_ (fun _ => rfl)
    intro x
    rw [zero_add, Finset.sum_eq_zero, sub_zero]
    intro i hi
    simp [seriesCoeff, zeros i (Finset.mem_range.mp hi)]
  have pow := (isBigO_refl (fun x => (t x) ^ (p:ℂ)) l).norm_right
  have logs := (isBigO_refl (fun x => log (t x) ^ k) l).norm_right
  refine (((h.mul pow).mul logs).congr' (identity.mono fun _ e => e.symm) .rfl).trans
    (IsBigO.of_bound 1 ?_)
  filter_upwards [ht.eventually self_mem_nhdsWithin,
    (tendsto_norm_nhdsNE_zero.comp ht).eventually (mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)))] with x hx hs
  have nz : t x ≠ 0 := hx
  have pos := norm_pos_iff.mpr nz
  have le := Real.rpow_le_rpow_of_exponent_ge pos (le_of_lt (show ‖t x‖ < 1 from hs)) order
  rw [Real.rpow_add pos,Real.rpow_natCast] at le
  rw [norm_pow, norm_cpow_real, one_mul,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right le (by positivity)

theorem seriesPositivePath : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with t ht using ofReal_ne_zero.mpr (ne_of_gt ht)

/-- Punctured complex disks and real paths use the same finite-limit rule. -/
theorem seriesFinite {c : ℂ} {r : ℝ} (ht : Tendsto t l (𝓝[≠] 0)) (hr : 0 < r)
    (h : (fun x => F (t x) - c) =O[l] (fun x => ‖t x‖ ^ r * ‖log (t x)‖ ^ (0:ℕ))) :
    Tendsto (fun x => F (t x)) l (𝓝 c) := by
  have m := tendsto_norm_nhdsNE_zero.comp ht
  have s : Tendsto (fun x => ‖t x‖ ^ r) l (𝓝 0) := by
    simpa [Real.zero_rpow hr.ne'] using (m.mono_right nhdsWithin_le_nhds).rpow_const (Or.inr hr.le)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (h.norm_left.trans_tendsto (by simpa using s))

/-- The coordinate t is the displacement, its negative on a left path,
or the signed reciprocal at infinity. -/
@[expose] def SeriesError (F : ℂ → ℂ) (r : ℝ) (k : ℕ) :=
  F =O[𝓝[≠] 0] fun z => ‖z‖ ^ r * ‖log z‖ ^ k

theorem seriesLocal {n k : ℕ} {p r : ℝ} (A : ℂ → ℂ)
    (ha : AnalyticAt ℂ A 0) (zeros : SeriesZeros A n) (order : r ≤ (n:ℝ) + p)
    (identity : ∀ᶠ z in 𝓝[≠] (0:ℂ), F z = A z * z ^ (p:ℂ) * log z ^ k) :
    SeriesError F r k := seriesWeighted (F := F) tendsto_id ha zeros order identity

@[expose] def SeriesRight (F : ℂ → ℂ) (r : ℝ) (k : ℕ) :=
  (fun x : ℝ => F x) =O[𝓝[>] 0] (fun x => ‖(x:ℂ)‖ ^ r * ‖log x‖ ^ k)

theorem seriesRestrict {r : ℝ} {k : ℕ} (h : SeriesError F r k) :
    SeriesRight F r k :=
  IsBigO.comp_tendsto h seriesPositivePath

/-- A remainder with fewer logarithms also meets a weaker log-weighted bound. -/
theorem seriesWeakenLog {r : ℝ} {j : ℕ} (k : ℕ) (le : j ≤ k) (h : SeriesError F r j) : SeriesError F r k := by
  refine IsBigO.trans h (IsBigO.of_bound 1 ?_)
  filter_upwards [(Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).eventually
    (eventually_le_atBot (-1))] with t ht
  have large : 1 ≤ ‖log t‖ := by
    have b := neg_le_abs (log t).re
    rw [log_re] at b
    exact le_trans (by rw [log_re]; change Real.log ‖t‖ ≤ -1 at ht; linarith) (abs_re_le_norm (log t))
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ large le) (by positivity)

/-- Pass a certified complex error estimate to limitLeadingTerm, retaining
an explicit equality with the real path. A strictly higher power matters. -/
theorem seriesLeading {f : ℝ → ℝ} {c e r : ℝ} {k : ℕ} (gap : e < r)
    (real : ∀ᶠ x : ℝ in 𝓝[>] 0, F x = ↑(f x - c * x ^ e * Real.log x ^ k))
    (bound : SeriesError F r 0) :
    (fun x => f x - c * x ^ e * Real.log x ^ k) =o[𝓝[>] 0]
      (fun x => x ^ e * Real.log x ^ k) := by
  have h := seriesRestrict bound
  unfold SeriesRight at h
  have hr : (fun x => f x - c * x ^ e * Real.log x ^ k) =O[𝓝[>] 0] (fun x => x ^ r) := by
    apply IsBigO.of_norm_left
    refine h.norm_left.congr' ?_ ?_
    · filter_upwards [real] with x hx; rw [hx, norm_real]
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp [abs_of_pos (show 0 < x from hx)]
  have small : (fun x : ℝ => x ^ r) =o[𝓝[>] 0] (fun x => x ^ e) := by
    apply isLittleO_of_tendsto'
    · filter_upwards [self_mem_nhdsWithin] with x hx using fun h0 =>
        ((Real.rpow_pos_of_pos (show 0 < x from hx) e).ne' h0).elim
    have pos := sub_pos.mpr gap
    have s : Tendsto (fun x : ℝ => x ^ (r-e)) (𝓝[>] 0) (𝓝 0) := by
      have i : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa [Real.zero_rpow pos.ne'] using i.rpow_const (Or.inr pos.le)
    refine s.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using Real.rpow_sub hx _ _
  refine (hr.trans_isLittleO small).trans_isBigO (IsBigO.of_bound 1 ?_)
  filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1))] with x hx
  rw [one_mul,norm_mul,norm_pow,Real.norm_eq_abs (Real.log x)]
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by linarith [neg_le_abs (Real.log x)]))

/-- A logarithmic change of coordinate, valid even in the punctured
complex disk. Bounded argument leaves only the real log to control. -/
theorem seriesLogCoordinate : Tendsto (fun z : ℂ => z * log z) (𝓝[≠] 0) (𝓝 0) := by
  have m : Tendsto (fun z : ℂ => ‖z‖) (𝓝[≠] 0) (𝓝[>] 0) := tendsto_norm_nhdsNE_zero
  have small : Tendsto (fun z : ℂ => |Real.log ‖z‖| * ‖z‖ + Real.pi * ‖z‖) (𝓝[≠] 0) (𝓝 0) := by
    have s := ((tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp m).abs
    simpa [Function.comp_def,abs_mul] using s.add ((m.mono_right nhdsWithin_le_nhds).const_mul Real.pi)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ small
  filter_upwards with z
  rw [norm_mul, mul_comm, ← add_mul]
  have b := norm_le_abs_re_add_abs_im (log z)
  rw [log_re,log_im] at b
  exact mul_le_mul_of_nonneg_right (b.trans (by gcongr; exact abs_arg_le_pi z)) (norm_nonneg z)

theorem seriesLogCompose {n k : ℕ} {r : ℝ} (A : ℂ → ℂ)
    (ha : AnalyticAt ℂ A 0) (zeros : SeriesZeros A n) (order : (n:ℝ) = r) (le : n ≤ k)
    (identity : ∀ᶠ z in 𝓝[≠] (0:ℂ), F z = A (z * log z)) : SeriesError F r k := by
  apply seriesWeakenLog k le
  refine (seriesAlong (seriesRemainder ha n) seriesLogCoordinate).congr' ?_ ?_
  · filter_upwards [identity] with z hz
    rw [zero_add,hz,Finset.sum_eq_zero,sub_zero]
    intro i hi
    simp [seriesCoeff,zeros i (Finset.mem_range.mp hi)]
  · filter_upwards with z
    rw [norm_mul,mul_pow,← order, Real.rpow_natCast]
