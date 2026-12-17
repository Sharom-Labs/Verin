module
public import Cedar.Verified.LehmerLoop
public import Cedar.Verified.Gcd
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer
namespace Cedar.Verified

/-- Workspace for Lehmer's bit count, signed small products and addition. -/
def workspace (n : Nat) := n+2 < Usize.max ∧ 64*n < 2^64

theorem workspace.down {m n : Nat} (h : workspace n) (le : m ≤ n) : workspace m := by
  unfold workspace at *; omega

theorem bits_bound (a : View) (na : normalized a.val) (large : 2 < a.val.length)
    (cap : workspace a.val.length) : magnitude.bit_length a ⦃ n => 63 ≤ n.val ∧ mag a.val < 2^n.val ⦄ := by
  unfold magnitude.bit_length
  simp [core.slice.Slice.is_empty,show a.val ≠ [] by intro h; simp [h] at large]
  step as ⟨i,hi⟩
  step as ⟨x,hx⟩
  step as ⟨m,hm⟩
  have me : m.val = a.val.length := by rw [hm,usize64]; rfl
  step as ⟨j,hj⟩
  have size := cap.2
  step as ⟨t,ht⟩
  have ie : i.val = a.val.length-1 := hi
  have xp : 0 < x.val := by
    simp [normalized] at na
    rw [hx]; specialize na (by omega)
    exact Nat.pos_of_ne_zero (by simpa only [ie] using na)
  apply spec_bind (leading x xp)
  rintro k ⟨lt,_,up⟩
  step as ⟨s,hs⟩
  have sk : s.val = k.val := by scalar_tac
  step as ⟨b,hb⟩
  step as ⟨n,hn⟩
  have small : x.val < 2^b.val := by
    apply (Nat.mul_lt_mul_right (Nat.two_pow_pos k.val)).mp
    rw [← pow_add,show b.val+k.val = 64 by omega]; exact up
  have ib : i.val < a.val.length := by omega
  have e : mag a.val = low a.val i.val + x.val*weight i.val := by
    unfold mag; rw [show a.val.length = i.val+1 by omega,low_succ _ _ ib,← hx]; rfl
  have le : low a.val i.val < weight i.val := low_bound _ _ ib.le
  have mul := Nat.mul_le_mul_right (weight i.val) small
  rw [Nat.succ_mul] at mul
  refine ⟨by omega,?_⟩
  rw [show n.val = b.val+64*i.val by omega,pow_add]
  unfold weight at *; omega

theorem leading_prefix (a : View) (s : U64) (small : mag a.val / 2^s.val < 2^63) :
    (do let v ← magnitude.shift_right a s
        let o ← magnitude.to_u128 v.deref
        let t ← lift (core.option.Option.unwrap_or o 0#u128)
        lift (UScalar.hcast .I128 t)) ⦃ x => x.val = (mag a.val / 2^s.val : Nat) ⦄ := by
  apply spec_bind (right_shift a s)
  rintro v ⟨nv,ev⟩
  have len := length_bound nv (show mag v.val < weight 2 by unfold weight; omega)
  apply spec_bind (two_words v.deref (by simpa [alloc.vec.Vec.deref] using len))
  rintro _ ⟨u,rfl,eu⟩
  simp [alloc.vec.Vec.deref,ev] at eu
  step as ⟨t,ht⟩
  simp [core.option.Option.unwrap_or] at ht
  subst t; rw [← eu]
  exact UScalar.hcast_inBounds_spec .I128 u (by scalar_tac)

end Cedar.Verified
