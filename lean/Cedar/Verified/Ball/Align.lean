module
public import Cedar.Verified.Ball.Basic
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

structure Light (s : Scaled) : Prop where
  good : valid s.mantissa
  small : limbs s.mantissa ≤ limit
  lower : -(2^80) ≤ s.exponent.val
  upper : s.exponent.val ≤ 2^80

def close (a b : Scaled) := -(8*(limit:ℤ)) ≤ a.exponent.val-b.exponent.val ∧
    a.exponent.val-b.exponent.val ≤ 8*(limit:ℤ)

structure Sum (a b z : Scaled) : Prop where
  good : valid z.mantissa
  cap : workspace (limbs z.mantissa)
  safe : z.exponent.val ≤ 2^120
  eq : scaledValue z = scaledValue a + scaledValue b
  align : value a.mantissa ≠ 0 → value b.mantissa ≠ 0 →
    z.exponent.val = min a.exponent.val b.exponent.val
  source : z.exponent = a.exponent ∨ z.exponent = b.exponent

theorem Sum.flip {a b z} (h : Sum a b z) : Sum b a z :=
  ⟨h.good,h.cap,h.safe,by rw [h.eq,add_comm],(fun hb ha => by rw [h.align ha hb,min_comm]),h.source.symm⟩

def widen (a : D) : Scaled := ⟨a.mantissa,IScalar.cast .I128 a.exponent⟩

@[simp] theorem widen_exp (a : D) : (widen a).exponent.val = a.exponent.val := by
  simp [widen]

@[simp] theorem widen_real (a : D) : scaledValue (widen a) = real a := by rw [scaledValue,widen_exp]; rfl

@[simp] theorem of_eq (a : D) : Scaled.of a = ok (widen a) := by
  simp [Scaled.of,dyadic.Dyadic.impl.mantissa,dyadic.Dyadic.impl.exponent,integer_clone,lift,widen]

@[simp] theorem scaled_clone (a : Scaled) : Scaled.Insts.CoreCloneClone.clone a = ok a := by
  simp [Scaled.Insts.CoreCloneClone.clone,integer_clone,core.clone.impls.CloneI128.clone,lift]

theorem Bounded.light {a : D} (h : Bounded a) : Light (widen a) :=
  ⟨h.mant,h.size,by rw [widen_exp]; scalar_tac,by rw [widen_exp]; scalar_tac⟩

theorem Light.cap {a : Scaled} (h : Light a) : workspace (limbs a.mantissa) := by
  have := h.small; have := limit_eq; have := space; unfold workspace; omega

theorem shift_size {x y : Integer} {k : Nat} (hy : valid y) (e : value y = value x*2^k) :
    limbs y ≤ limbs x + k := by
  apply limbs_le hy; rw [e,Int.natAbs_mul,Int.natAbs_pow,weight_add]
  apply Nat.mul_lt_mul_of_lt_of_le (limbs_bound x) _ (by unfold weight; positivity)
  change 2^k ≤ 2^(64*k); exact Nat.pow_le_pow_right (by decide) (by omega)

theorem aligned {a b : Scaled} (ha : Light a) (hb : Light b) (k : Nat) (hk : k ≤ 8*limit)
    (e : b.exponent.val = a.exponent.val+k) (z : Integer) (hz : valid z)
    (ez : value z = value a.mantissa + value b.mantissa * 2^k) : Sum a b ⟨z,a.exponent⟩ := by
  refine ⟨hz,?_,by have := ha.upper; simp only; omega,?_,by intros; simp only; omega,.inl rfl⟩
  · have la := ha.small; have lb := hb.small
    have bound : limbs z ≤ 9*limit+1 := by
      apply limbs_le hz
      have x := (limbs_bound a.mantissa).trans_le (weight_mono (show limbs a.mantissa ≤ 9*limit by omega))
      have y : (value b.mantissa * 2^k).natAbs < weight (9*limit) := by
        apply Nat.lt_of_lt_of_le _ (weight_mono (show limbs b.mantissa+k ≤ 9*limit by omega))
        rw [Int.natAbs_mul,Int.natAbs_pow,weight_add]
        apply Nat.mul_lt_mul_of_lt_of_le (limbs_bound _) _ (by unfold weight; positivity)
        change 2^k ≤ 2^(64*k); exact Nat.pow_le_pow_right (by decide) (by omega)
      rw [ez,weight_add,show weight 1 = 2^64 by rfl]
      apply Nat.lt_of_le_of_lt (Int.natAbs_add_le _ _); omega
    have := space; have := limit_eq; unfold workspace; simp only; omega
  · simp [scaledValue,ez,e,unit_add]; ring

theorem scaled_add (a b : Scaled) (ha : Light a) (hb : Light b) (near : close a b) :
    Scaled.add a b ⦃ Sum a b ⦄ := by
  have la := ha.small; have lb := hb.small; have sz := space; have lim := limit_eq
  unfold close at near
  simp only [Scaled.add,zero_eq _ ha.good,zero_eq _ hb.good,bind_ok,scaled_clone,decide_eq_true_eq]
  split
  · rename_i z; simp only [spec_ok]
    exact ⟨hb.good,hb.cap,by have := hb.upper; omega,by simp [scaledValue,z],by intros; contradiction,.inr rfl⟩
  split
  · rename_i z; simp only [spec_ok]
    exact ⟨ha.good,ha.cap,by have := ha.upper; omega,by simp [scaledValue,z],by intros; contradiction,.inl rfl⟩
  split
  · rename_i eq
    apply spec_bind (integer_add_spec _ _ ha.good hb.good (has_room (by omega)) (has_room (by omega)))
    rintro z ⟨hz,ez⟩; simp only [spec_ok]
    exact aligned ha hb 0 (by omega) (by simp [eq]) z hz (by simpa using ez)
  split
  · step as ⟨d,hd⟩
    apply spec_bind (IScalar.hcast_inBounds_spec .U64 d (by scalar_tac)); intro k hk
    apply spec_bind (left _ hb.good k (by omega)); rintro y ⟨hy,ey⟩
    have ly := shift_size hy ey
    apply spec_bind (integer_add_spec _ _ ha.good hy (has_room (by omega)) (has_room (by omega)))
    rintro z ⟨hz,ez⟩; simp only [spec_ok]
    exact aligned ha hb k.val (by omega) (by omega) z hz (by rw [ez,ey])
  · step as ⟨d,hd⟩
    apply spec_bind (IScalar.hcast_inBounds_spec .U64 d (by scalar_tac)); intro k hk
    apply spec_bind (left _ ha.good k (by omega)); rintro y ⟨hy,ey⟩
    have ly := shift_size hy ey
    apply spec_bind (integer_add_spec _ _ hy hb.good (has_room (by omega)) (has_room (by omega)))
    rintro z ⟨hz,ez⟩; simp only [spec_ok]
    exact (aligned hb ha k.val (by omega) (by omega) z hz (by rw [ez,ey,add_comm])).flip

end Cedar.Verified.Enclosure
