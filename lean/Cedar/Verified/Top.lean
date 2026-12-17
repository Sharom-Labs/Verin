module
public import Cedar.Verified.Preview
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic magnitude.division
namespace Cedar.Verified

/-- The last D4 subtraction records an underflow modulo the window, not
    modulo the entire dividend. -/
theorem sub_top (w : Words) (j : Usize) (x t : U128) (inb : j.val < w.val.length)
    (hx : x.val = w.val[j.val].val) (ht : t.val ≤ 2^64) (clear : clearFrom w.val (j.val+1)) :
    (if x < t then do
      let b ← magnitude.LIMB_BASE
      let u ← x + b
      let v ← u - t
      let (_,back) ← w.index_mut_usize j
      let z ← lift (UScalar.cast .U64 v)
      ok (back z)
    else do
      let u ← x - t
      let (_,back) ← w.index_mut_usize j
      let z ← lift (UScalar.cast .U64 u)
      ok (back z)) ⦃ r => r.val.length = w.val.length ∧ clearFrom r.val (j.val+1) ∧
       (if x < t then mag r.val + t.val*weight j.val = mag w.val + weight (j.val+1) ∧
                       mag w.val < t.val*weight j.val
        else mag r.val + t.val*weight j.val = mag w.val) ⦄ := by
  have small : x.val < 2^64 := by rw [hx]; scalar_tac
  split
  · have le : x.val+1 ≤ t.val := by scalar_tac
    rw [base_eq]; simp
    step as ⟨u,hu⟩; step as ⟨v,hv⟩; step as ⟨_,back,_,hb⟩; step as ⟨z,hz⟩
    have digit : z.val+t.val = x.val+2^64 := by scalar_tac
    simp only [hb,alloc.vec.Vec.set_val_eq,List.length_set]
    refine ⟨trivial,clear_set _ _ _ _ (by omega) clear,?_,?_⟩
    · have ch := mag_set w.val j.val z inb
      rw [← hx] at ch
      have h := congrArg (fun n => n*weight j.val) digit
      simp only [Nat.add_mul] at h
      rw [weight_add,Nat.mul_comm (weight _),show weight 1 = 2^64 by rfl]
      unfold weight at *; omega
    · rw [window_top inb clear,← hx]
      have b : low w.val j.val < weight j.val := low_bound _ _ inb.le
      have := Nat.mul_le_mul_right (weight j.val) le
      rw [Nat.succ_mul] at this; omega
  · step as ⟨u,hu⟩; step as ⟨_,back,_,hb⟩; step as ⟨z,hz⟩
    have digit : z.val+t.val = x.val := by scalar_tac
    simp only [hb,alloc.vec.Vec.set_val_eq,List.length_set]
    refine ⟨trivial,clear_set _ _ _ _ (by omega) clear,?_⟩
    have ch := mag_set w.val j.val z inb
    rw [← hx,← digit,Nat.add_mul] at ch
    unfold weight; omega

theorem top_carry (w : Words) (j : Usize) (x c : U128) (z : U64) (inb : j.val < w.val.length)
    (hx : x.val = w.val[j.val].val) (hc : c.val ≤ 1) (clear : clearFrom w.val (j.val+1))
    (hz : z.val = (x.val+c.val)%2^64) (large : weight (j.val+1) ≤ mag w.val + c.val * weight j.val) :
    mag (w.val.set j.val z) + weight (j.val+1) = mag w.val + c.val * weight j.val := by
  have small : x.val < 2^64 := by rw [hx]; scalar_tac
  have carry : x.val+c.val = 2^64 := by
    by_contra! he
    have le : x.val+c.val+1 ≤ 2^64 := by omega
    have := Nat.mul_le_mul_right (weight j.val) le
    have b : low w.val j.val < weight j.val := low_bound _ _ inb.le
    rw [Nat.succ_mul,Nat.add_mul] at this
    rw [window_top inb clear,← hx,weight_add,Nat.mul_comm (weight j.val),show weight 1 = 2^64 by rfl] at large
    omega
  have ch := mag_set w.val j.val z inb
  rw [← hx,hz,carry,Nat.mod_self,Nat.zero_mul,Nat.add_zero] at ch
  rw [weight_add,Nat.mul_comm (weight j.val),show weight 1 = 2^64 by rfl,← carry,Nat.add_mul,← Nat.add_assoc]
  rw [← ch]; rfl

end Cedar.Verified
