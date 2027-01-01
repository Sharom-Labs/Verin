module
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Verin.PolylogBranch

/-! Conjugation and the duplication formula of the polylogarithm, for every
complex order, on the whole cut plane. Both hold for the series in the unit
disk and extend by uniqueness of the continuation. -/
@[expose] public section
namespace Verin.Rules
open Complex Filter Set Verin.PolylogBranch
open scoped ComplexConjugate Topology

/-! ### Conjugation -/

private theorem conjugateMem {z : ℂ} (hz : z ∈ slitOne) : conj z ∈ slitOne := by
  rw [mem_slitOne_iff] at hz ⊢
  rw [conj_re, conj_im, neg_ne_zero]
  exact hz

private theorem naturalPowerConjugate (s : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) ^ conj s = conj (((n : ℂ) + 1) ^ s) := by
  have hp : ((n : ℂ) + 1) ∈ slitPlane := by
    refine Or.inl ?_
    rw [add_re, natCast_re, one_re]
    positivity
  have h := conj_cpow ((n : ℂ) + 1) (conj s) (slitPlane_arg_ne_pi hp)
  rw [conj_conj, map_add, map_natCast, map_one] at h
  exact h

/-- `Li` of the conjugate order at the conjugate point. For a real order the
function is real on `(-∞, 1)`. -/
theorem polylogConjugate (s : ℂ) {z : ℂ} (hz : z ∈ slitOne) :
    polylog (conj s) (conj z) = conj (polylog s z) := by
  have hd : DifferentiableOn ℂ (fun w => conj (polylog (conj s) (conj w))) slitOne := by
    intro w hw
    have h := ((analyticOnNhd_polylog (conj s) (conj w) (conjugateMem hw)).differentiableAt)
    exact (differentiableAt_conj_conj_iff.2 h).differentiableWithinAt
  have he := eqOn_slitOne_of_eq_on_ball (hd.analyticOnNhd isOpen_slitOne)
    (analyticOnNhd_polylog s) (fun w hw => ?_) hz
  · have hc := congrArg conj he
    rw [conj_conj] at hc
    exact hc
  · have hn : ‖conj w‖ < 1 := by rwa [norm_conj]
    have h1 := hasSum_conj'.2 (hasSum_polylog (s := conj s) hn)
    refine h1.unique ((hasSum_polylog (s := s) hw).congr_fun ?_)
    intro n
    rw [map_div₀, map_pow, conj_conj, naturalPowerConjugate, conj_conj]

/-! ### Duplication -/

/-- The points whose square is off the cut. Both roots are then off it too. -/
def squareDomain : Set ℂ := {z | z ^ 2 ∈ slitOne}

private theorem isOpenSquareDomain : IsOpen squareDomain :=
  isOpen_slitOne.preimage (by fun_prop)

private theorem starConvexSquareDomain : StarConvex ℝ 0 squareDomain := by
  intro z hz p a hp ha hpa
  have h1 : a ^ 2 ≤ 1 := pow_le_one₀ ha (by linarith)
  have h := starConvex_slitOne (show z ^ 2 ∈ slitOne from hz) (sub_nonneg.2 h1) (sq_nonneg a)
    (sub_add_cancel 1 (a ^ 2))
  have he : (a ^ 2 : ℝ) • z ^ 2 = (a • z) ^ 2 := by
    rw [Complex.real_smul, Complex.real_smul, ofReal_pow, mul_pow]
  rw [smul_zero, zero_add, he] at h
  rw [smul_zero, zero_add]
  exact h

private theorem squareDomainSubset {z : ℂ} (hz : z ∈ squareDomain) : z ∈ slitOne := by
  have h := (mem_slitOne_iff).1 (show z ^ 2 ∈ slitOne from hz)
  rw [mem_slitOne_iff]
  by_contra hc
  rw [not_or, not_not, not_lt] at hc
  rw [pow_two, mul_im, mul_re, hc.1] at h
  rcases h with h | h
  · exact h (by ring)
  · nlinarith [hc.2]

private theorem squareDomainNeg {z : ℂ} (hz : z ∈ squareDomain) : -z ∈ squareDomain := by
  change (-z) ^ 2 ∈ slitOne
  rw [neg_sq]
  exact hz

private theorem duplicationSeries (s : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    polylog s z + polylog s (-z) = 2 ^ (1 - s) * polylog s (z ^ 2) := by
  have hn : ‖-z‖ < 1 := by rwa [norm_neg]
  have hq : ‖z ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz two_ne_zero
  have hl := (hasSum_polylog (s := s) hz).add (hasSum_polylog (s := s) hn)
  have hr := (hasSum_polylog (s := s) hq).mul_left ((2 : ℂ) ^ (1 - s))
  refine hl.unique ?_
  have h0 : HasSum (fun k : ℕ => z ^ (2 * k + 1) / (((2 * k : ℕ) : ℂ) + 1) ^ s +
      (-z) ^ (2 * k + 1) / (((2 * k : ℕ) : ℂ) + 1) ^ s) 0 := by
    have hv (k : ℕ) : z ^ (2 * k + 1) / (((2 * k : ℕ) : ℂ) + 1) ^ s +
        (-z) ^ (2 * k + 1) / (((2 * k : ℕ) : ℂ) + 1) ^ s = 0 := by
      have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
      rw [ho.neg_pow, neg_div, add_neg_cancel]
    simp only [hv]
    exact hasSum_zero
  have h1 : HasSum (fun k : ℕ => z ^ (2 * k + 1 + 1) / (((2 * k + 1 : ℕ) : ℂ) + 1) ^ s +
      (-z) ^ (2 * k + 1 + 1) / (((2 * k + 1 : ℕ) : ℂ) + 1) ^ s)
      (2 ^ (1 - s) * polylog s (z ^ 2)) := by
    have hv (k : ℕ) : z ^ (2 * k + 1 + 1) / (((2 * k + 1 : ℕ) : ℂ) + 1) ^ s +
        (-z) ^ (2 * k + 1 + 1) / (((2 * k + 1 : ℕ) : ℂ) + 1) ^ s =
        2 ^ (1 - s) * ((z ^ 2) ^ (k + 1) / ((k : ℂ) + 1) ^ s) := by
      have he : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
      have hb : (((2 * k + 1 : ℕ) : ℂ) + 1) ^ s = (2 : ℂ) ^ s * ((k : ℂ) + 1) ^ s := by
        have h := natCast_mul_natCast_cpow 2 (k + 1) s
        have hc : ((2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) = ((2 * k + 1 : ℕ) : ℂ) + 1 := by
          push_cast
          ring
        rw [hc, Nat.cast_ofNat, Nat.cast_succ k] at h
        exact h
      have hp : (2 : ℂ) ^ (1 - s) = 2 / 2 ^ s := by
        rw [cpow_sub _ _ two_ne_zero, cpow_one]
      rw [he.neg_pow, hb, hp, ← pow_mul, show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
        div_mul_div_comm]
      ring
    simp only [hv]
    exact hr
  have h := HasSum.even_add_odd
    (f := fun n : ℕ => z ^ (n + 1) / ((n : ℂ) + 1) ^ s + (-z) ^ (n + 1) / ((n : ℂ) + 1) ^ s) h0 h1
  rw [zero_add] at h
  exact h

/-- `Li_s(z) + Li_s(-z) = 2 ^ (1 - s) Li_s(z²)` wherever `z²` is off
`[1, ∞)`. At such a point both terms on the left are off the cut as well. -/
theorem polylogDuplication (s : ℂ) {z : ℂ} (hz : z ^ 2 ∈ slitOne) :
    polylog s z + polylog s (-z) = 2 ^ (1 - s) * polylog s (z ^ 2) := by
  have hl : AnalyticOnNhd ℂ (fun w => polylog s w + polylog s (-w)) squareDomain := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) isOpenSquareDomain
    have h1 := (analyticOnNhd_polylog s w (squareDomainSubset hw)).differentiableAt
    have h2 := (analyticOnNhd_polylog s (-w)
      (squareDomainSubset (squareDomainNeg hw))).differentiableAt
    exact (h1.fun_add (h2.comp w (hasDerivAt_neg w).differentiableAt)).differentiableWithinAt
  have hr : AnalyticOnNhd ℂ (fun w => 2 ^ (1 - s) * polylog s (w ^ 2)) squareDomain := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) isOpenSquareDomain
    have h1 := (analyticOnNhd_polylog s (w ^ 2) hw).differentiableAt
    have hp : DifferentiableAt ℂ (fun x : ℂ => x ^ 2) w := (hasDerivAt_pow 2 w).differentiableAt
    have h2 : DifferentiableAt ℂ (fun x : ℂ => polylog s (x ^ 2)) w :=
      DifferentiableAt.comp (g := polylog s) w h1 hp
    exact (h2.const_mul ((2 : ℂ) ^ (1 - s))).differentiableWithinAt
  have hz0 : (0 : ℂ) ∈ squareDomain := by
    change (0 : ℂ) ^ 2 ∈ slitOne
    rw [zero_pow two_ne_zero]
    exact mem_slitOne_of_norm_lt_one (by rw [norm_zero]; exact one_pos)
  have hc : IsPreconnected squareDomain :=
    (starConvexSquareDomain.isPathConnected hz0).isConnected.isPreconnected
  refine hl.eqOn_of_preconnected_of_eventuallyEq hr hc hz0 ?_ hz
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
  exact duplicationSeries s (mem_ball_zero_iff.1 hw)

end Verin.Rules
