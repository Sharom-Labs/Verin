module
public import Verin.Verified.Prefix
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer
namespace Verin.Verified

theorem limbs_bound (x : Integer) : (value x).natAbs < weight (limbs x) := by
  rcases x with ⟨i | ⟨b,w⟩⟩
  · simp [value,limbs]; split <;> simp [weight] <;> scalar_tac
  · cases b <;> simpa [value,limbs] using mag_bound w.val

theorem limbs_le {x : Integer} (hx : valid x) {n : Nat} (lt : (value x).natAbs < weight n) :
    limbs x ≤ n := by
  rcases x with ⟨i | ⟨b,w⟩⟩
  · cases n with
    | zero => simp [weight,value] at lt; simp [limbs]; omega
    | succ n => simp [limbs]; split <;> omega
  · apply length_bound hx.1; cases b <;> simpa [value] using lt

theorem limbs_mono {x y : Integer} (hx : valid x) (le : (value x).natAbs ≤ (value y).natAbs) :
    limbs x ≤ limbs y := limbs_le hx (le.trans_lt (limbs_bound y))

theorem product_limbs {x y z : Integer} (hz : valid z) (eq : value z = value x * value y) :
    limbs z ≤ limbs x + limbs y := by
  apply limbs_le hz
  rw [eq,Int.natAbs_mul,weight_add]; exact Nat.mul_lt_mul_of_lt_of_lt (limbs_bound _) (limbs_bound _)

theorem sum_limbs {x y z : Integer} (hz : valid z) (eq : value z = value x + value y) :
    limbs z ≤ max (limbs x) (limbs y) + 1 := by
  apply limbs_le hz
  rw [eq,weight_add,show weight 1 = 2^64 by rfl]
  have := (limbs_bound x).trans_le (weight_mono (Nat.le_max_left (limbs x) (limbs y)))
  have := (limbs_bound y).trans_le (weight_mono (Nat.le_max_right (limbs x) (limbs y)))
  omega

theorem has_room {x : Integer} (lt : limbs x < Usize.max) : room x := by
  rcases x with ⟨i | ⟨b,w⟩⟩
  · trivial
  · exact lt

theorem factor_product (x : View) (cap : workspace x.val.length) (a : I128)
    (small : a.val.natAbs ≤ 2^63) :
    (do let i ← magnitude.magnitude_of_i128 a
        let f ← lift (UScalar.cast .U64 i)
        magnitude.multiplication.multiply_limb x f)
    ⦃ v => normalized v.val ∧ v.val.length < Usize.max ∧
      signed (a < 0#i128) (mag v.val) = (mag x.val : Int)*a.val ⦄ := by
  apply spec_bind (wide_abs a); intro i hi
  apply spec_bind (UScalar.cast_inBounds_spec .U64 i (by scalar_tac)); intro f hf
  have := cap.1
  apply spec_mono (limb_spec x f (by omega))
  rintro v ⟨nv,ev⟩
  have bound : mag v.val < weight (x.val.length+1) := by
    rw [ev,weight_add]; exact Nat.mul_lt_mul_of_lt_of_lt (mag_bound _) (by unfold weight; scalar_tac)
  have := length_bound nv bound
  refine ⟨nv,by omega,?_⟩
  simp [signed,ev,hf,hi]; split
  · rw [abs_of_neg (by omega)]; ring
  · rw [abs_of_nonneg (by omega)]

theorem combine (x y : View) (cx : workspace x.val.length) (cy : workspace y.val.length) (a b : I128)
    (sa : a.val.natAbs ≤ 2^63) (sb : b.val.natAbs ≤ 2^63) : gcd.combine x a y b
    ⦃ z => valid z ∧ value z = Lehmer.row (mag x.val) (mag y.val) a.val b.val ⦄ := by
  unfold gcd.combine
  rw [← Std.bind_assoc,← Std.bind_assoc,Std.bind_assoc (magnitude.magnitude_of_i128 a)]
  apply spec_bind (factor_product x cx a sa)
  rintro u ⟨hu,ru,eu⟩
  rw [← Std.bind_assoc,← Std.bind_assoc,Std.bind_assoc (magnitude.magnitude_of_i128 b)]
  apply spec_bind (factor_product y cy b sb)
  rintro v ⟨hv,rv,ev⟩
  have h := add_signed (a < 0#i128) (b < 0#i128) u.deref v.deref
    (by simpa [alloc.vec.Vec.deref] using hu) (by simpa [alloc.vec.Vec.deref] using hv)
    (by simpa [alloc.vec.Vec.deref] using ru) (by simpa [alloc.vec.Vec.deref] using rv)
  apply spec_mono h
  rintro z ⟨hz,ez⟩; simp [alloc.vec.Vec.deref] at ez eu ev
  exact ⟨hz,by rw [ez,eu,ev]; unfold Lehmer.row; ring⟩

end Verin.Verified
