module
public import Verin.Verified.Ball.Divide
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer dyadic scaled rounding
namespace Verin.Verified.Enclosure

theorem divide_sign (a b : ℤ) :
    orient (decide (a < 0) != decide (b < 0)) ((|a|:ℤ)/(|b|:ℤ) : ℝ) = (a:ℝ)/b := by
  by_cases x : a < 0 <;> by_cases y : b < 0
  · rw [abs_of_neg x,abs_of_neg y]; simp [orient,x,y]
  · rw [abs_of_neg x,abs_of_nonneg (by omega)]; simp [orient,x,y,neg_div]
  · rw [abs_of_nonneg (by omega : 0 ≤ a),abs_of_neg y]; simp [orient,x,y,div_neg]
  · rw [abs_of_nonneg (by omega : 0 ≤ a),abs_of_nonneg (by omega : 0 ≤ b)]; simp [orient,x,y]

theorem Prepared.round {x z} {p : U64} (h : Prepared x p.val z) (mode : Rounding) :
    Scaled.round z.1 z.2 p mode ⦃ success (Rounded x p.val mode) ⦄ :=
  scaled_round _ h.good h.cap h.safe _ _ _ _ h.inp

theorem abs_fit {x : Integer} {d : D} (h : Bounded d) (e : value x = |value d.mantissa|) :
    (value x).natAbs < 2^(8*limit) := by
  have l := h.fit.mono (show limit ≤ 8*limit by omega)
  unfold precision at l; rw [e]; rcases le_total 0 (value d.mantissa) with t|t
  · rwa [abs_of_nonneg t]
  · rwa [abs_of_nonpos t,Int.natAbs_neg]

theorem div_round (a b : D) (ha : Bounded a) (hb : Bounded b)
    (p : U64) (hp : p.val ≤ limit) (mode : Rounding) (run : Exec) (hr : ready (some run)) :
    rounded.Dyadic.divide_rounded a b p mode run ⦃ success (Rounded (real a/real b) p.val mode) ⦄ := by
  simp only [rounded.Dyadic.divide_rounded,dyadic.Dyadic.impl.mantissa,dyadic.Dyadic.impl.exponent,
    dyadic.Dyadic.is_negative,negative_eq _ ha.mant,negative_eq _ hb.mant,dyadic.Dyadic.is_zero,
    zero_eq _ ha.mant,zero_eq _ hb.mant,bind_ok,decide_eq_true_eq,zero_def]
  split
  · simp
  split
  · simp
  rename_i nb; split
  · rename_i z; simp only [spec_ok,success_ok]
    exact rounded_exact zero_good (zero_short _) (by rw [(real_zero a).mpr z,zero_div,zero_val]) mode
  rename_i na
  apply spec_bind (absolute _ ha.mant); rintro u ⟨hu,eu⟩
  signed_cast f hf
  apply spec_bind (absolute _ hb.mant); rintro v ⟨hv,ev⟩
  signed_cast g hg
  take_ok (divide_magnitudes _ _ hu hv (by rw [eu]; exact abs_pos.mpr na) (by rw [ev]; exact abs_pos.mpr nb)
    (abs_fit ha eu) (abs_fit hb ev) f g (by rw [abs_le]; scalar_tac) (by rw [abs_le]; scalar_tac)
    (decide (value a.mantissa < 0) != decide (value b.mantissa < 0)) p hp run hr) with z hz
  obtain ⟨s,sticky⟩ := z; simp
  rw [eu,ev,hf,hg,divide_sign] at hz
  have eq : real a / real b = (value a.mantissa:ℝ)/value b.mantissa * unit (a.exponent.val-b.exponent.val) := by
    unfold real unit; rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]; ring
  rw [eq]; exact hz.round mode
end Verin.Verified.Enclosure
