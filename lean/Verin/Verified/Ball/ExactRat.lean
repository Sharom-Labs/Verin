module
public import Verin.Verified.Ball.Rational
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer dyadic scaled rounding
namespace Verin.Verified.Enclosure

open rational

theorem positive_fraction (m : Integer) (hm : valid m) (f : I128) {n : Nat}
    (sz : n ≤ 64*limit) (nz : value m ≠ 0) (fit : (value m).natAbs < 2^n) (k : U64)
    (hk : (k.val:ℤ) = f.val) (bound : (value m).natAbs * 2^k.val < 2^n) :
    (do let a ← bits.Integer.shift_left m k; Rational.from_integer a)
      ⦃ r => Fits r n ∧ (ratValue r:ℝ) = value m * unit f.val ⦄ := by
  have l := bits_le hm fit; have := space
  have kn : k.val < n := by
    by_contra! ge; have := Nat.pow_le_pow_right (by decide : 0 < 2) ge
    have := Nat.le_mul_of_pos_left (2^k.val) (show 0 < (value m).natAbs by omega); omega
  apply spec_bind (left m hm k (by omega)); rintro a ⟨ha,ea⟩
  simp only [Rational.from_integer,Integer.ONE,Integer.small,bind_ok,spec_ok]
  refine ⟨⟨(from_integer_normal _ ha).1,?_,?_⟩,?_⟩
  · change (value a).natAbs < _; rw [ea,Int.natAbs_mul,Int.natAbs_pow]; exact bound
  · change 1 < 2^n; exact one_lt_pow₀ (by decide) (by omega)
  · rw [(from_integer_normal _ ha).2,ea,← hk,unit_nat]; push_cast; rfl

theorem negative_fraction (m : Integer) (hm : valid m) (odd : (value m).natAbs%2=1)
    (f : I128) {n : Nat} (sz : n ≤ 64*limit) (fit : (value m).natAbs < 2^n) (k : U64)
    (hk : (k.val:ℤ) = -f.val) (kn : k.val < n) :
    (do let d ← bits.Integer.shift_left ⟨.Small 1#i64⟩ k; Rational.from_reduced_parts m d)
      ⦃ r => Fits r n ∧ (ratValue r:ℝ) = value m * unit f.val ⦄ := by
  have := space
  apply spec_bind (left ⟨.Small 1#i64⟩ trivial k (by simp [limbs]; omega)); rintro d ⟨hd,ed⟩
  rw [show value ⟨.Small 1#i64⟩ = 1 by rfl,one_mul] at ed
  simp only [Rational.from_reduced_parts,spec_ok]
  refine ⟨⟨⟨hm,hd,?_,?_⟩,fit,?_⟩,?_⟩
  · change 0 < value d; rw [ed]; positivity
  · rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_eq_natAbs,ed,Int.natAbs_pow]
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd)).pow_right _
  · change (value d).natAbs < _; rw [ed,Int.natAbs_pow]; exact Nat.pow_lt_pow_right (by decide) kn
  · rw [rat_cast]; simp only [ed,Int.cast_pow,Int.cast_ofNat]
    rw [show f.val = -(k.val:ℤ) by omega,unit,zpow_neg,zpow_natCast,div_eq_mul_inv]
end Verin.Verified.Enclosure
