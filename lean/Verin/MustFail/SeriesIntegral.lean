module
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Verin.Rules.Integration
public import Verin.Rules.SeriesRemainders

public section
namespace Verin.MustFail
open Verin.Rules Complex Filter Topology Asymptotics

/-- Dropping positivity in a leading factor changes the principal branch. -/
theorem seriesNegativeFactors : log ((-1:ℂ) * -1) ≠ log (-1) + log (-1) := by
  intro h
  have e := congrArg Complex.im h
  simp [log_neg_one] at e
  linarith [Real.pi_pos]

/-- On the zero set of u the log-absolute rule need not hold, even for
Lean's totalized log. -/
theorem logAbsAtZero : ¬ HasDerivAt (fun t : ℝ => Real.log |t|) (1 / (0:ℝ)) 0 := by
  intro h
  simp only [Real.log_abs] at h
  exact (Real.continuousAt_log_iff.mp h.continuousAt) rfl

/-- Equality of totalized derivatives is not a substitute for the
certificate's differentiability premise. -/
theorem integralCorner : deriv (fun t : ℝ => |t|) 0 = 0 ∧
    ¬ HasDerivAt (fun t : ℝ => |t|) 0 0 := by
  exact ⟨deriv_zero_of_not_differentiableAt not_differentiableAt_abs_zero,
    fun h => not_differentiableAt_abs_zero h.differentiableAt⟩

-- Exercise the hypotheses with nonconstant inputs, including the cut.
example : HasDerivAt (fun x : ℝ => ∫ t in (0:ℝ)..x, (t:ℂ)) ((2:ℝ):ℂ) 2 :=
  derivativeIntegral (integralRealPath isOpen_univ isConnected_univ
    continuous_ofReal.continuousOn (Set.mem_univ 0)) (Set.mem_univ _)

example : ContinuousAt (fun t : ℝ => log (t:ℂ)) (-1) :=
  (seriesRealPath (w := fun t => (t:ℂ)) continuous_ofReal.continuousAt
    continuous_ofReal.continuousAt (Eventually.of_forall fun _ => rfl) (by simp)).1

example : ∀ᶠ z in 𝓝[≠] (0:ℂ), log (z*(1+z)) = log z + log (1+z) := by
  have h := seriesSplitNearPositiveAxis (W := fun z => 1+z) (analyticAt_const.add analyticAt_id)
    (Eventually.of_forall fun t => by simp) (by simp)
  exact h.mono fun _ e => e.1

example (p : ℂ) (n : ℕ) : SeriesBound (fun z => (1+z)^p) 0
    (seriesCoeff (fun z => (1+z)^p) 0) n :=
  (seriesPowerRecurrence (f := fun z => 1+z) (analyticAt_const.add analyticAt_id) (by simp) p n).1

/-- W(z) = 1 - iz is entire with W(0) positive, but does not preserve
reality. The proposed split fails at *every* negative real approach. -/
theorem seriesNonrealUnit {t : ℝ} (ht : t < 0) :
    log ((t:ℂ)*(1-I*t)) ≠ log t + log (1-I*t) := by
  intro h
  have a : arg (t:ℂ) = Real.pi := arg_ofReal_of_neg ht
  have b : 0 < arg (1-I*(t:ℂ)) := by
    have m : 0 < (1-I*(t:ℂ)).im := by simpa using ht
    exact lt_of_le_of_ne (arg_nonneg_iff.mpr m.le) fun e => m.ne' (arg_eq_zero_iff.mp e.symm).2
  have e := congrArg im h
  rw [log_im,add_im,log_im,log_im,a] at e
  linarith [arg_le_pi ((t:ℂ)*(1-I*t))]

example (n : ℕ) : (fun t : ℝ => exp (t:ℂ) - ∑ k ∈ Finset.range n,
    (t:ℂ)^k * seriesCoeff exp 0 k) =O[𝓝[>] 0] fun t => ‖(t:ℂ)‖^n := by
  have path : Tendsto ofReal (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa [Function.comp_def] using seriesAlong (seriesExp (a := 0) analyticAt_id n).1 path
