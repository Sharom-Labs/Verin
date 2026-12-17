module
public import Cedar.Verified.DivideWord
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer magnitude.addition
namespace Cedar.Verified

theorem inc_loop (a : View) (v : Words) (c : U128) (hc : c.val = 1)
    (hv : v.val = []) (room : a.val.length < Usize.max) :
    add_limb_loop a v c 0#usize ⦃ p => p.1.val.length = a.val.length ∧ p.2.val ≤ 1 ∧
      mag p.1.val + p.2.val * weight a.val.length = mag a.val + 1 ⦄ := by
  unfold add_limb_loop
  apply loop.spec_decr_nat (fun (_,_,i) => a.val.length - i.val) (fun (w,k,i) =>
    i.val ≤ a.val.length ∧ w.val.length = i.val ∧ k.val ≤ 1 ∧
      mag w.val + k.val * weight i.val = low a.val i.val + 1)
  · rintro ⟨w,k,i⟩ ⟨hi,len,hk,e⟩
    simp only [add_limb_loop.body]
    split
    · have lt : i.val < a.val.length := by scalar_tac
      step as ⟨x,hx⟩
      step as ⟨y,hy⟩
      step as ⟨t,ht⟩
      step as ⟨d,hd⟩
      step as ⟨u,hu⟩
      step as ⟨r,hr⟩
      step as ⟨j,hj⟩
      rw [Nat.shiftRight_eq_div_pow] at hr
      have digit : d.val + r.val * 2^64 = x.val + k.val := by scalar_tac
      refine ⟨by omega,by simp [hu,len,hj],by scalar_tac,?_,by omega⟩
      rw [hu,mag_push,len,hj,low_succ _ _ lt,← hx,weight_add]
      change _ + d.val * weight i.val + r.val * (weight i.val * 2^64) = _ + x.val * weight i.val + 1
      have mul := congrArg (fun n => n * weight i.val) digit
      rw [Nat.mul_comm (weight i.val),← Nat.mul_assoc r.val]
      simp only [Nat.add_mul] at mul; omega
    · rw [show i.val = a.val.length by scalar_tac] at e
      simp only [spec_ok]; exact ⟨by scalar_tac,hk,e⟩
  · simp [hc,hv,weight,mag,low]

theorem increment (v : Words) (room : v.val.length < Usize.max) :
    add_limb v.deref 1#u64 ⦃ w => mag w.val = mag v.val + 1 ⦄ := by
  have len : v.deref.val.length < Usize.max := by simpa [alloc.vec.Vec.deref] using room
  unfold add_limb
  step as ⟨n,hn⟩
  step as ⟨c,hc⟩
  apply spec_bind (inc_loop v.deref _ c (by scalar_tac) (by simp [alloc.vec.Vec.with_capacity]) len)
  rintro ⟨w,k⟩ ⟨lw,hk,e⟩
  simp [alloc.vec.Vec.deref] at lw hk e
  simp
  split
  · rename_i h; simpa [h] using e
  · step as ⟨d,hd⟩
    step as ⟨u,hu⟩
    rw [hu,mag_push,lw,show d.val = k.val by scalar_tac]; exact e

theorem floor_same (s : Bool) (a b q r : Nat) (e : q*b+r=a) (lt : r < b) :
    floorLaw (signed s a) (signed s b) q (signed s r) := by
  cases s <;> simp [floorLaw,signed,← e] <;> omega

theorem floor_exact (s t : Bool) (ne : s ≠ t) (a b q : Nat) (e : q*b=a) (pos : 0 < b) :
    floorLaw (signed s a) (signed t b) (-q) 0 := by
  cases s <;> cases t <;> simp [floorLaw,signed,← e] at ne ⊢ <;> omega

theorem floor_adjust (s t : Bool) (ne : s ≠ t) (a b q r u : Nat) (e : q*b+r=a)
    (_lt : r < b) (pos : 0 < r) (diff : u+r=b) :
    floorLaw (signed s a) (signed t b) (-(↑(q+1 : Nat))) (signed t u) := by
  have adj : (q+1)*b = a+u := by rw [Nat.add_mul,Nat.one_mul]; omega
  have eq := congrArg (fun n : Nat => (n : Int)) adj
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_one] at eq
  cases s <;> cases t <;> simp [floorLaw,signed,-neg_add_rev] at ne ⊢ <;> omega

end Cedar.Verified
