module
public import Cedar.Verified.Exp.LogTwo
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Exp
open Enclosure

theorem signed_floor (m : ℤ) (s : Nat) :
    |(signed (decide (m < 0)) (m.natAbs/2^s):ℝ) - (m:ℝ)/2^s| ≤ 1 := by
  have e := floor_error m.natAbs (2^s) (Nat.two_pow_pos _)
  simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_natAbs,Int.cast_abs] at e
  rw [cast_signed]; unfold Enclosure.orient
  by_cases z : m < 0
  · rw [abs_of_neg (by exact_mod_cast z : (m:ℝ)<0),neg_div,sub_neg_eq_add] at e
    simp [z]; rw [neg_sub_left,abs_neg,add_comm]; exact e
  · rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt z : (0:ℝ)≤m)] at e; simpa [z] using e

structure ScaledInt (x : ℝ) (w : Nat) (m : Integer) : Prop where
  good : valid m
  small : limbs m ≤ 3*limit
  close : |(value m:ℝ) - x*2^w| ≤ 1

theorem from_dyadic (m : D) (h : Bounded m) (w : U64) (hw : w.val ≤ limit)
    (he : m.exponent.val ≤ 1048576) : fixed.from_dyadic m w ⦃ ScaledInt (real m) w.val ⦄ := by
  have lim := limit_eq; have sp := space; have sm := h.size
  simp only [fixed.from_dyadic,dyadic.Dyadic.impl.exponent,dyadic.Dyadic.impl.mantissa,bind_ok,
    fixed.shift_left,fixed.shift_right]
  signed_cast i hi; wide_cast j hj; step as ⟨k,hk⟩
  have eq : real m*2^w.val = value m.mantissa * unit k.val := by rw [real,hk,hi,hj,unit_add,unit_nat,mul_assoc]
  split
  · apply spec_bind (IScalar.hcast_inBounds_spec .U64 k (by scalar_tac)); intro t ht
    apply spec_mono (left _ h.mant t (by omega)); rintro v ⟨hv,ev⟩
    refine ⟨hv,?_,?_⟩
    · apply Nat.le_trans (bits_le hv (n := limit+t.val) ?_) (by omega)
      rw [ev,Int.natAbs_mul,Int.natAbs_pow,pow_add]
      exact Nat.mul_lt_mul_of_pos_right h.fit (Nat.two_pow_pos _)
    · rw [eq,ev,← ht,unit_nat]; simp
  step as ⟨l,hl⟩
  apply spec_bind (IScalar.hcast_inBounds_spec .U64 l (by scalar_tac)); intro t ht
  apply spec_mono (truncation _ h.mant (has_room (by omega)) t); rintro v ⟨hv,ev⟩
  refine ⟨hv,Nat.le_trans (limbs_mono (y := m.mantissa) hv ?_) (by omega),?_⟩
  · rw [ev]; unfold signed; split <;> simp only [Int.natAbs_neg,Int.natAbs_natCast] <;> exact Nat.div_le_self _ _
  · rw [eq,ev,show k.val = -(t.val:ℤ) by omega,unit,zpow_neg,zpow_natCast,← div_eq_mul_inv]
    exact signed_floor _ _

open exponential

theorem perturb (k : I64) : reduction_error k ⦃ p => p.val = 1+3*k.val.natAbs ⦄ := by
  unfold reduction_error
  suffices (if k < 0#i64 then do
        let i ← lift (IScalar.cast .I128 k)
        let j ← -. i
        ok (IScalar.hcast .U128 j)
      else ok (IScalar.hcast .U128 k)) ⦃ m => m.val = k.val.natAbs ⦄ by
    apply spec_bind this; intro m hm
    have : k.val.natAbs ≤ 2^63 := by scalar_tac
    unfold constants.CONSTANT_ERROR; step as ⟨a,ha⟩; step as ⟨b,hb⟩; step as ⟨c,hc⟩; scalar_tac
  split
  · signed_cast i hi; step as ⟨j,hj⟩; scalar_tac
  · simp only [spec_ok]; scalar_tac
end Cedar.Verified.Exp
