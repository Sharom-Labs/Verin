module
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Verin.EllipticCompleteSeries

noncomputable def value (c : ℕ → ℂ) (z : ℂ) : ℂ := ∑' n : ℕ, c n * z ^ n

private theorem value_shift (c : ℕ → ℂ) (z : ℂ)
    (h : Summable fun n : ℕ => c n * z ^ n) :
    value c z = c 0 + z * value (fun n => c (n + 1)) z := by
  unfold value
  rw [← h.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, pow_zero, mul_one, pow_succ, ← tsum_mul_left]
  congr 1
  congr 1
  funext n
  ring

private theorem value_sub (a b : ℕ → ℂ) (z : ℂ)
    (ha : Summable fun n : ℕ => a n * z ^ n) (hb : Summable fun n : ℕ => b n * z ^ n) :
    value (fun n => a n - b n) z = value a z - value b z := by
  simp only [value, sub_mul, ha.tsum_sub hb]

noncomputable def slope (c : ℕ → ℂ) (n : ℕ) : ℂ := (n + 1 : ℂ) * c (n + 1)

noncomputable def second (c : ℕ → ℂ) (n : ℕ) : ℂ := c n / (1 - 2 * n : ℂ)

def MomentRecurrence (c : ℕ → ℂ) : Prop := ∀ n : ℕ,
  ((2 : ℂ) * (n + 1)) ^ 2 * c (n + 1) = (2 * n + 1) ^ 2 * c n

private theorem second_coeff (c : ℕ → ℂ) (n : ℕ) :
    2 * slope (second c) n = second c (n + 1) - c (n + 1) := by
  have h : (1 - 2 * (n + 1) : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 - 2 * ((n : ℤ) + 1) : ℤ) ≠ 0 by omega)
  simp only [slope, second, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private theorem first_coeff (c : ℕ → ℂ) (hc : MomentRecurrence c) (n : ℕ) :
    2 * slope c n = second c (n + 1) - c (n + 1) + (2 * (n : ℂ) + 1) * c n := by
  let d : ℂ := 2 * n + 1
  have hd : d ≠ 0 := by dsimp [d]; exact_mod_cast (show (2 * (n : ℕ) + 1) ≠ 0 by omega)
  have e : (1 - 2 * (n + 1) : ℂ) = -d := by simp only [d]; ring
  have h := hc n
  simp only [slope, second, Nat.cast_add, Nat.cast_one, e, div_neg_eq_neg_div]
  apply (mul_left_cancel₀ hd : d * _ = d * _ → _)
  have hh : d * (c (n + 1) / d) = c (n + 1) := by field_simp
  have haux : d * (-(c (n + 1) / d) - c (n + 1) + d * c n) =
      d ^ 2 * c n - c (n + 1) * d - c (n + 1) := by
    rw [mul_add, mul_sub, mul_neg, hh]; ring
  change _ = d * (-(c (n + 1) / d) - c (n + 1) + d * c n)
  rw [haux, ← h]
  dsimp [d]; ring

/-- The complete second-kind derivative identity, before division by `z`.
The series hypotheses are satisfied by the normalized sine moments on the unit disk. -/
private theorem second_slope_identity (c : ℕ → ℂ) (z : ℂ)
    (hK : Summable fun n : ℕ => c n * z ^ n)
    (hE : Summable fun n : ℕ => second c n * z ^ n) :
    2 * z * value (slope (second c)) z = value (second c) z - value c z := by
  rw [← value_sub _ _ _ hE hK]
  have hs : Summable (fun n : ℕ => (second c n - c n) * z ^ n) := by
    simpa only [sub_mul] using hE.sub hK
  rw [value_shift _ _ hs]
  simp only [second, Nat.cast_zero, mul_zero, sub_zero, div_one, sub_self, zero_add, value]
  rw [mul_comm (2 : ℂ) z, mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  congr 1
  funext n
  rw [← mul_assoc, second_coeff]
  rfl

private theorem value_add (a b : ℕ → ℂ) (z : ℂ)
    (ha : Summable fun n : ℕ => a n * z ^ n) (hb : Summable fun n : ℕ => b n * z ^ n) :
    value (fun n => a n + b n) z = value a z + value b z := by
  simp only [value, add_mul, ha.tsum_add hb]

private theorem value_scale (a : ℕ → ℂ) (r z : ℂ) :
    value (fun n => r * a n) z = r * value a z := by
  simp only [value, ← tsum_mul_left, mul_assoc]

private theorem phase_equation (c : ℕ → ℂ) (z : ℂ)
    (hK : Summable fun n : ℕ => c n * z ^ n)
    (hD : Summable fun n : ℕ => slope c n * z ^ n) :
    value (fun n => (2 * (n : ℂ) + 1) * c n) z = value c z + 2 * z * value (slope c) z := by
  let d (n : ℕ) := (n : ℂ) * c n
  have hd0 : d 0 = 0 := by simp [d]
  have hds : (fun n => d (n + 1)) = slope c := by
    funext n
    change ((n + 1 : ℕ) : ℂ) * c (n + 1) = (n + 1 : ℂ) * c (n + 1)
    push_cast
    rfl
  have hd : Summable (fun n : ℕ => d n * z ^ n) := by
    apply (summable_nat_add_iff 1).1
    convert hD.mul_right z using 1
    funext n
    have hn := congrFun hds n
    rw [hn, pow_succ, mul_assoc]
  have hshift := value_shift d z hd
  rw [hd0, zero_add, hds] at hshift
  have hsc : Summable fun n : ℕ => (2 * d n) * z ^ n := by
    simpa only [mul_assoc] using hd.mul_left (2 : ℂ)
  have he : (fun n : ℕ => (2 * (n : ℂ) + 1) * c n) = fun n => c n + 2 * d n := by
    funext n; simp only [d]; ring
  rw [he, value_add _ _ _ hK hsc, value_scale, hshift]
  ring

/-- The complete first-kind derivative identity, before division by `z(1-z)`. -/
private theorem first_slope_identity (c : ℕ → ℂ) (hc : MomentRecurrence c) (z : ℂ)
    (hK : Summable fun n : ℕ => c n * z ^ n)
    (hE : Summable fun n : ℕ => second c n * z ^ n)
    (hD : Summable fun n : ℕ => slope c n * z ^ n) :
    2 * z * (1 - z) * value (slope c) z = value (second c) z - (1 - z) * value c z := by
  let p (n : ℕ) := (2 * (n : ℂ) + 1) * c n
  let s (n : ℕ) := second c (n + 1) - c (n + 1)
  have hs : Summable fun n : ℕ => (second c n - c n) * z ^ n := by
    simpa only [sub_mul] using hE.sub hK
  have hp : Summable (fun n : ℕ => p n * z ^ n) := by
    -- Separate the factor of n, which is a shift of the slope sequence.
    have hd : Summable (fun n : ℕ => ((n : ℂ) * c n) * z ^ n) := by
      apply (summable_nat_add_iff 1).1
      simpa only [slope, Nat.cast_add, Nat.cast_one, pow_succ, mul_assoc] using hD.mul_right z
    convert hK.add (hd.mul_left (2 : ℂ)) using 1
    funext n; simp only [p]; ring
  have shift := value_shift (fun n => second c n - c n) z hs
  have hz0 : second c 0 - c 0 = 0 := by simp [second]
  rw [hz0, zero_add, value_sub _ _ _ hE hK] at shift
  have split : 2 * z * value (slope c) z = z * value s z + z * value p z := by
    rw [show 2 * z * value (slope c) z = z * value (fun n => 2 * slope c n) z by
      rw [value_scale]; ring]
    · by_cases hz : z = 0
      · simp [hz]
      have hs' : Summable (fun n : ℕ => s n * z ^ n) := by
        have ht := (summable_nat_add_iff 1).2 hs
        have ht' : Summable (fun n : ℕ => (s n * z ^ n) * z) := by
          simpa only [s, pow_succ, mul_assoc] using ht
        exact (summable_mul_right_iff hz).1 ht'
      have huv : (fun n => 2 * slope c n) = fun n => s n + p n := funext (first_coeff c hc)
      rw [huv]
      rw [value_add _ _ _ hs' hp, mul_add]
  rw [phase_equation c z hK hD, ← shift] at split
  linear_combination (norm := ring) split

end Verin.EllipticCompleteSeries

@[expose] public section
namespace Verin.EllipticCompleteSeries

/-- The normalized sine moments times the binomial coefficient of `(1-x)^(-1/2)`. -/
noncomputable def moment : ℕ → ℂ
  | 0 => 1
  | n + 1 => moment n * ((2 * (n : ℂ) + 1) / (2 * (n + 1))) ^ 2

private theorem moment_recurrence : MomentRecurrence moment := by
  intro n
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  change (2 * ((n : ℂ) + 1)) ^ 2 * (moment n * ((2 * (n : ℂ) + 1) / (2 * (n + 1))) ^ 2) = _
  field_simp

noncomputable def K (m : ℂ) : ℂ := (Real.pi : ℂ) / 2 * value moment m
noncomputable def E (m : ℂ) : ℂ := (Real.pi : ℂ) / 2 * value (second moment) m

/-- A local derivative majorant for the termwise derivative of a complete series. -/
structure SeriesDomain (c : ℕ → ℂ) (z : ℂ) : Prop where
  bound : ∃ (D : Set ℂ) (u : ℕ → ℝ), IsOpen D ∧ IsPreconnected D ∧ 0 ∈ D ∧ z ∈ D ∧
    Summable u ∧ (∀ n : ℕ, ∀ t ∈ D, ‖c n * (n * t ^ (n - 1))‖ ≤ u n)

private theorem hasDerivAt_value {c : ℕ → ℂ} {z : ℂ} (h : SeriesDomain c z) :
    HasDerivAt (value c) (value (slope c) z) z := by
  obtain ⟨D, u, hopen, hconn, h0, hz, hu, hbound⟩ := h.bound
  have h₀ : Summable (fun n : ℕ => c n * (0 : ℂ) ^ n) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp [zero_pow (by simpa using hn : n ≠ 0)]
  let t (n : ℕ) := c n * (n * z ^ (n - 1))
  have ht : Summable t := .of_norm_bounded hu fun n => hbound _ _ hz
  refine (hasDerivAt_tsum_of_isPreconnected hu hopen hconn
    (fun n x _ => (hasDerivAt_pow n x).const_mul (c n)) hbound h0 h₀ hz).congr_deriv ?_
  change (∑' n : ℕ, t n) = _
  rw [← ht.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, t, Nat.cast_zero, zero_mul, mul_zero, zero_add,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, value, slope]
  congr 1
  funext n
  ring

private theorem value_zero (c : ℕ → ℂ) : value c 0 = c 0 := by
  unfold value
  rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
  simp

end Verin.EllipticCompleteSeries

namespace Verin.Rules
open Verin.EllipticCompleteSeries
variable {f : ℂ → ℂ} {z df : ℂ}

theorem derivativeCompleteEllipticFirstKind (h : HasDerivAt f df z)
    (h0 : f z ≠ 0) (h1 : f z ≠ 1) (hbound : SeriesDomain moment (f z))
    (hK : Summable fun n : ℕ => moment n * (f z) ^ n)
    (hE : Summable fun n : ℕ => second moment n * (f z) ^ n)
    (hD : Summable fun n : ℕ => slope moment n * (f z) ^ n) :
    HasDerivAt (fun t => K (f t)) (((E (f z) - (1 - f z) * K (f z)) /
      (2 * f z * (1 - f z))) * df) z := by
  have hn : 2 * f z * (1 - f z) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) h0) (sub_ne_zero.mpr h1.symm)
  refine (((hasDerivAt_value hbound).const_mul ((Real.pi : ℂ) / 2)).comp z h).congr_deriv ?_
  have hs := first_slope_identity moment moment_recurrence (f z) hK hE hD
  have ha : ((Real.pi : ℂ) / 2) * value (Verin.EllipticCompleteSeries.slope moment) (f z) =
      (E (f z) - (1 - f z) * K (f z)) / (2 * f z * (1 - f z)) := by
    apply (eq_div_iff hn).2
    unfold K E
    linear_combination (norm := ring) ((Real.pi : ℂ) / 2) * hs
  simpa only [div_mul_eq_mul_div] using congrArg (· * df) ha

theorem derivativeCompleteEllipticSecondKind (h : HasDerivAt f df z)
    (h0 : f z ≠ 0) (hbound : SeriesDomain (second moment) (f z))
    (hK : Summable fun n : ℕ => moment n * (f z) ^ n)
    (hE : Summable fun n : ℕ => second moment n * (f z) ^ n) :
    HasDerivAt (fun t => E (f t)) (((E (f z) - K (f z)) / (2 * f z)) * df) z := by
  have hn : 2 * f z ≠ 0 := mul_ne_zero (by norm_num) h0
  refine (((hasDerivAt_value hbound).const_mul ((Real.pi : ℂ) / 2)).comp z h).congr_deriv ?_
  have hs := second_slope_identity moment (f z) hK hE
  have ha : ((Real.pi : ℂ) / 2) * value (Verin.EllipticCompleteSeries.slope (second moment)) (f z) =
      (E (f z) - K (f z)) / (2 * f z) := by
    apply (eq_div_iff hn).2
    unfold K E
    linear_combination (norm := ring) ((Real.pi : ℂ) / 2) * hs
  simpa only [div_mul_eq_mul_div] using congrArg (· * df) ha

theorem derivativeCompleteEllipticFirstKindAtZero (h : HasDerivAt f df z)
    (h0 : f z = 0) (hbound : SeriesDomain moment (f z)) :
    HasDerivAt (fun t => K (f t)) ((Real.pi : ℂ) / 8 * df) z := by
  refine (((hasDerivAt_value hbound).const_mul ((Real.pi : ℂ) / 2)).comp z h).congr_deriv ?_
  rw [h0, value_zero]
  norm_num [Verin.EllipticCompleteSeries.slope, moment]; ring_nf; simp

theorem derivativeCompleteEllipticSecondKindAtZero (h : HasDerivAt f df z)
    (h0 : f z = 0) (hbound : SeriesDomain (second moment) (f z)) :
    HasDerivAt (fun t => E (f t)) (-(Real.pi : ℂ) / 8 * df) z := by
  refine (((hasDerivAt_value hbound).const_mul ((Real.pi : ℂ) / 2)).comp z h).congr_deriv ?_
  rw [h0, value_zero]
  norm_num [Verin.EllipticCompleteSeries.slope, second, moment]; ring

end Verin.Rules
