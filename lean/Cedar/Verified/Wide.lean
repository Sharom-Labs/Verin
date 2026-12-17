module
public import Cedar.Verified.Integer
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer
namespace Cedar.Verified

theorem wide_abs (x : I128) : magnitude.magnitude_of_i128 x
    ⦃ z => z.val = x.val.natAbs ⦄ := by
  unfold magnitude.magnitude_of_i128
  split
  · simp only [spec_ok]; scalar_tac
  · step as ⟨a,ha⟩
    step as ⟨b,hb⟩
    step as ⟨c,hc⟩
    step as ⟨d,hd⟩
    all_goals scalar_tac

theorem wide_limbs (x : U128) (h : 2^63 ≤ x.val) : magnitude.from_u128 x
    ⦃ v => normalized v.val ∧ mag v.val = x.val ⦄ := by
  unfold magnitude.from_u128
  dsimp only
  split
  · step as ⟨lo,hl⟩
    step as ⟨v,hv⟩
    · simp [alloc.vec.Vec.with_capacity]; scalar_tac
    simp [alloc.vec.Vec.with_capacity] at hv
    step as ⟨hi,hh⟩
    step as ⟨top,ht⟩
    rw [Nat.shiftRight_eq_div_pow] at hh
    split
    · step as ⟨w,hw⟩
      simp [hw,hv,normalized,mag,low]; scalar_tac
    · simp [hv,normalized,mag,low]; scalar_tac
  · scalar_tac

theorem pack (b : Bool) (v : alloc.vec.Vec U64) (hn : normalized v.val) :
    Integer.from_sign_magnitude b v ⦃ z => valid z ∧ value z =
      if b then -(mag v.val : Int) else mag v.val ⦄ := by
  unfold Integer.from_sign_magnitude
  apply spec_bind (trim_spec v hn)
  intro w hw; subst w
  by_cases empty : v.val.length = 0
  · simp [alloc.vec.Vec.is_empty, empty, Integer.ZERO, Integer.small, valid, value, mag, low]
  simp [alloc.vec.Vec.is_empty, empty]
  split
  · have one : v.val.length = 1 := by scalar_tac
    step as ⟨a,ha⟩
    have av : mag v.val = a.val := by simp [mag_one one,ha]
    cases b <;> simp [minimum,av]
    · step as ⟨j,hj⟩
      have h : j.val = 9223372036854775807 := by rw [hj]; rfl
      split
      · apply spec_bind (UScalar.hcast_inBounds_spec .I64 a (by scalar_tac))
        intro k hk
        simp [Integer.small,valid,value]; scalar_tac
      · simp [valid,value,hn,av]; omega
    · split
      · apply spec_bind (UScalar.hcast_inBounds_spec .I64 a (by scalar_tac))
        intro k hk
        step as ⟨m,hm⟩
        simp [Integer.small,valid,value]; scalar_tac
      · split
        · rename_i h; rw [h]; simp [Integer.small,valid,value,I64.rMin]
        · simp [valid,value,hn,av]; scalar_tac
  · have two : 2 ≤ v.val.length := by scalar_tac
    have h := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 64 ≤ 64*(v.val.length-1) by omega)) (mag_lower hn (by omega))
    cases b <;> simp [valid,value,hn] <;> omega

theorem pack_wide (x : I128) (h : 2^63 ≤ x.val.natAbs) :
    (do let m ← magnitude.magnitude_of_i128 x
        let v ← magnitude.from_u128 m
        Integer.from_sign_magnitude (x < 0#i128) v) ⦃ z => valid z ∧ value z = x.val ⦄ := by
  apply spec_bind (wide_abs x)
  intro m hm
  apply spec_bind (wide_limbs m (by omega))
  rintro v ⟨hn,hv⟩
  apply spec_mono (pack _ v hn)
  rintro z ⟨hz,e⟩
  refine ⟨hz, ?_⟩
  simp [e,hv,hm]; split
  · rw [abs_of_neg (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]

@[step] theorem from_i128_spec (x : I128) :
    Integer.from_i128 x ⦃ z => valid z ∧ value z = x.val ⦄ := by
  unfold Integer.from_i128
  step as ⟨lo,hl⟩
  have l : lo.val = -9223372036854775808 := by rw [hl]; rfl
  split
  · step as ⟨hi,hh⟩
    have u : hi.val = 9223372036854775807 := by rw [hh]; rfl
    split
    · apply spec_bind (IScalar.cast_inBounds_spec .I64 x (by scalar_tac))
      intro y hy
      simp [Integer.small,valid,value,hy]
    · exact pack_wide x (by scalar_tac)
  · exact pack_wide x (by scalar_tac)


open integer.arithmetic

@[step] theorem add_small_spec (x y : I64) :
    arithmetic.Integer.add ⟨.Small x⟩ ⟨.Small y⟩ ⦃ z => valid z ∧ value z = x.val + y.val ⦄ := by
  simp only [arithmetic.Integer.add]
  step as ⟨a,ha⟩
  step as ⟨b,hb⟩
  step as ⟨s,hs⟩
  apply spec_mono (from_i128_spec s)
  rintro z ⟨hz,e⟩; exact ⟨hz, by scalar_tac⟩

@[step] theorem subtract_small_spec (x y : I64) :
    arithmetic.Integer.subtract ⟨.Small x⟩ ⟨.Small y⟩ ⦃ z => valid z ∧ value z = x.val - y.val ⦄ := by
  simp only [arithmetic.Integer.subtract]
  step as ⟨a,ha⟩
  step as ⟨b,hb⟩
  step as ⟨s,hs⟩
  apply spec_mono (from_i128_spec s)
  rintro z ⟨hz,e⟩; exact ⟨hz, by scalar_tac⟩

@[step] theorem multiply_small_spec (x y : I64) (run : Option cedar_execution.run.Run) :
    arithmetic.Integer.multiply_checked ⟨.Small x⟩ ⟨.Small y⟩ run
    ⦃ r => ∃ z, r = core.result.Result.Ok z ∧ valid z ∧ value z = x.val * y.val ⦄ := by
  simp only [arithmetic.Integer.multiply_checked]
  step as ⟨a,ha⟩
  step as ⟨b,hb⟩
  have ax : a.val = x.val := by scalar_tac
  have by' : b.val = y.val := by scalar_tac
  have bound : |a.val * b.val| ≤ (2^63 : Int) * 2^63 := by
    rw [abs_mul]
    apply mul_le_mul (abs_le.mpr (by scalar_tac)) (abs_le.mpr (by scalar_tac))
      (abs_nonneg _) (by decide)
  obtain ⟨l,u⟩ := abs_le.mp bound
  step as ⟨s,hs⟩
  apply spec_bind (from_i128_spec s)
  rintro z ⟨hz,e⟩
  simp [hz,e,hs,ax,by']

example : arithmetic.Integer.add ⟨.Small core.num.I64.MAX⟩ ⟨.Small 1#i64⟩
    ⦃ z => valid z ∧ value z = 2^63 ⦄ := add_small_spec _ _

example : arithmetic.Integer.subtract ⟨.Small core.num.I64.MIN⟩ ⟨.Small 1#i64⟩
    ⦃ z => valid z ∧ value z = -(2^63) - 1 ⦄ := subtract_small_spec _ _

example : arithmetic.Integer.multiply_checked ⟨.Small core.num.I64.MIN⟩ ⟨.Small core.num.I64.MIN⟩ none
    ⦃ r => ∃ z, r = core.result.Result.Ok z ∧ valid z ∧ value z = 2^126 ⦄ :=
  multiply_small_spec _ _ none

end Cedar.Verified
