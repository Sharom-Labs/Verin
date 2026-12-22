module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace Verin.Rules

open MeasureTheory Set

def betaRegular (z : ℂ) : Prop := ∀ n : ℕ, z ≠ -n

noncomputable def beta (a b : ℂ) : ℂ := Complex.Gamma a * Complex.Gamma b / Complex.Gamma (a + b)

/-- The gamma quotient gives the complete beta integral in the convergent domain. -/
theorem beta_eq_integral {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    beta a b = Complex.betaIntegral a b := by
  have hr : betaRegular (a + b) := by
    intro n h
    have h₁ := congrArg Complex.re h
    simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re] at h₁
    linarith [Nat.cast_nonneg (α := ℝ) n]
  apply (div_eq_iff (Complex.Gamma_ne_zero hr)).2
  simpa [mul_comm] using Complex.Gamma_mul_Gamma_eq_betaIntegral ha hb

private theorem gamma_slope {z : ℂ} (hz : betaRegular z) :
    HasDerivAt Complex.Gamma (Complex.Gamma z * Complex.digamma z) z := by
  refine (Complex.differentiableAt_Gamma z hz).hasDerivAt.congr_deriv ?_
  rw [Complex.digamma_def, logDeriv_apply, mul_comm, div_mul_cancel₀ _ (Complex.Gamma_ne_zero hz)]

theorem derivativeBetaFirst {a b : ℂ} (ha : betaRegular a) (hs : betaRegular (a + b)) :
    HasDerivAt (fun t => beta t b) (beta a b * (Complex.digamma a - Complex.digamma (a + b))) a := by
  have hne := Complex.Gamma_ne_zero hs
  have hn := (gamma_slope ha).mul_const (Complex.Gamma b)
  have hd := (gamma_slope hs).comp a ((hasDerivAt_id a).add_const b)
  refine (hn.div hd hne).congr_deriv ?_
  dsimp [beta, id]
  field_simp

theorem derivativeBetaSecond {a b : ℂ} (hb : betaRegular b) (hs : betaRegular (a + b)) :
    HasDerivAt (beta a) (beta a b * (Complex.digamma b - Complex.digamma (a + b))) b := by
  have h := derivativeBetaFirst hb (b := a) (by simpa [add_comm] using hs)
  simpa [beta, mul_comm (Complex.Gamma b) (Complex.Gamma a), add_comm b a] using h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun t => by simp [beta, mul_comm, add_comm]))

noncomputable def betaDensity (a b t : ℝ) : ℝ := t ^ (a - 1) * (1 - t) ^ (b - 1)

noncomputable def betaIncomplete (a b x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, betaDensity a b t

noncomputable def betaIncompleteRegularized (a b x : ℝ) : ℝ :=
  betaIncomplete a b x / betaIncomplete a b 1

private theorem density_continuous {a b x : ℝ} (hx : 0 < x) (h₁ : x < 1) :
    ContinuousAt (betaDensity a b) x := by
  unfold betaDensity
  exact (continuousAt_id.rpow_const (.inl hx.ne')).mul
    ((continuousAt_const.sub continuousAt_id).rpow_const (.inl (sub_pos.mpr h₁).ne'))

theorem derivativeBetaIncomplete {a b x : ℝ} (ha : 0 < a) (hx : 0 < x) (h₁ : x < 1) :
    HasDerivAt (betaIncomplete a b) (betaDensity a b x) x := by
  have hi : IntervalIntegrable (betaDensity a b) volume 0 x := by
    apply IntervalIntegrable.mul_continuousOn
    · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    · apply continuousOn_of_forall_continuousAt
      intro t ht
      rw [uIcc_of_le hx.le] at ht
      exact (continuousAt_const.sub continuousAt_id).rpow_const
        (.inl (sub_pos.mpr (ht.2.trans_lt h₁)).ne')
  have hm : Measurable (betaDensity a b) := by
    unfold betaDensity
    fun_prop
  exact intervalIntegral.integral_hasDerivAt_right hi
    hm.stronglyMeasurable.stronglyMeasurableAtFilter (density_continuous hx h₁)

theorem derivativeBetaIncompleteRegularized {a b x : ℝ} (ha : 0 < a) (hx : 0 < x) (h₁ : x < 1) :
    HasDerivAt (betaIncompleteRegularized a b)
      (betaDensity a b x / betaIncomplete a b 1) x :=
  (derivativeBetaIncomplete ha hx h₁).div_const _

end Verin.Rules
