module
public import Cedar.Verified.Prefix
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer
namespace Cedar.Verified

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

theorem factor_product (x : Integer) (hx : valid x) (cap : workspace (limbs x)) (a : I128)
    (small : a.val.natAbs ≤ 2^63) : gcd.multiply_small_factor x a
    ⦃ z => valid z ∧ value z = value x*a.val ∧ room z ⦄ := by
  unfold gcd.multiply_small_factor
  apply spec_bind (from_i128_spec a)
  rintro y ⟨hy,ey⟩
  have len := limbs_le hy (show (value y).natAbs < weight 1 by rw [ey]; unfold weight; omega)
  have fit := cap.1
  apply spec_bind (fullMultiplication x y none hx hy rfl (by omega))
  rintro _ ⟨z,rfl,hz,ez⟩
  have := product_limbs hz ez
  simp only [spec_ok]; exact ⟨hz,by rw [ez,ey],has_room (by omega)⟩

theorem combine (x y : Integer) (hx : valid x) (hy : valid y)
    (cx : workspace (limbs x)) (cy : workspace (limbs y)) (a b : I128)
    (sa : a.val.natAbs ≤ 2^63) (sb : b.val.natAbs ≤ 2^63) : gcd.combine x a y b
    ⦃ z => valid z ∧ value z = Lehmer.row (value x) (value y) a.val b.val ⦄ := by
  unfold gcd.combine
  apply spec_bind (factor_product x hx cx a sa)
  rintro u ⟨hu,eu,ru⟩
  apply spec_bind (factor_product y hy cy b sb)
  rintro v ⟨hv,ev,rv⟩
  apply spec_mono (integer_add_spec u v hu hv ru rv)
  rintro z ⟨hz,ez⟩; exact ⟨hz,by rw [ez,eu,ev]; unfold Lehmer.row; ring⟩

end Cedar.Verified
