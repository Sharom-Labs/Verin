module
public import Cedar.Verified.Leading
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic magnitude
namespace Cedar.Verified

theorem merge_bits (x y z : U64) (s : Nat) (lt : s < 64) (hy : y.val < 2^s)
    (hz : z.val = (x.val <<< s) % U64.size) :
    (z ||| y).val = x.val % 2^(64-s) * 2^s + y.val := by
  have e : (z ||| y).val = z.val ||| y.val := by
    change (z.bv ||| y.bv).toNat = _; rw [BitVec.toNat_or]; rfl
  have pow : U64.size = 2^(64-s)*2^s := by rw [← pow_add,Nat.sub_add_cancel lt.le]; scalar_tac
  rw [e,hz,Nat.shiftLeft_eq,pow,Nat.mul_mod_mul_right,← Nat.shiftLeft_eq,
      ← Nat.shiftLeft_add_eq_or_of_lt hy,Nat.shiftLeft_eq]

theorem left_bits (a : View) (s : U32) (p : 0 < s.val) (lt : s.val < 64)
    (v : Words) (hv : v.val = []) (fit : a.val.length < Usize.max) :
    shift_left_loop2 a s v 0#usize 0#u64 ⦃ r => r.1.val.length = a.val.length ∧
      mag r.1.val + r.2.val * weight a.val.length = mag a.val * 2^s.val ⦄ := by
  have pow : 2^(64-s.val)*2^s.val = 2^64 := by rw [← pow_add,Nat.sub_add_cancel lt.le]
  unfold shift_left_loop2
  apply loop.spec_decr_nat (fun (_,i,_) => a.val.length-i.val) (fun (w,i,c) =>
    i.val ≤ a.val.length ∧ w.val.length = i.val ∧ c.val < 2^s.val ∧
    mag w.val + c.val * weight i.val = low a.val i.val * 2^s.val)
  · rintro ⟨w,i,c⟩ ⟨hi,len,hc,e⟩
    simp only [shift_left_loop2.body]
    split
    · have inb : i.val < a.val.length := by scalar_tac
      step as ⟨x,hx⟩
      step as ⟨z,hz⟩
      step as ⟨d,hd⟩
      step as ⟨u,hu⟩
      step as ⟨t,ht⟩
      step as ⟨k,hk⟩
      step as ⟨j,hj⟩
      have de := merge_bits x c z s.val lt hc hz; rw [← hd] at de
      rw [Nat.shiftRight_eq_div_pow,ht] at hk
      have bound : k.val < 2^s.val := by
        rw [hk,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),Nat.mul_comm,pow]; scalar_tac
      have digit : d.val + k.val * 2^64 = x.val * 2^s.val + c.val := by
        rw [de,hk,← pow,← Nat.mul_assoc,Nat.add_right_comm,← Nat.add_mul,Nat.mod_add_div']
      refine ⟨by omega,by simp [hu,len,hj],bound,?_,by omega⟩
      rw [hu,mag_push,len,hj,weight_add,low_succ _ _ inb,← hx]
      change mag w.val + d.val * weight i.val + k.val * (weight i.val * 2^64) =
        (low a.val i.val + x.val * weight i.val) * _
      calc
        _ = mag w.val + (d.val+k.val*2^64)*weight i.val := by ring
        _ = _ := by rw [digit,Nat.add_mul (low _ _),← e]; ring
    · have eq : i.val = a.val.length := by scalar_tac
      simp only [spec_ok]; exact ⟨len.trans eq,by rwa [eq] at e⟩
  · simp [hv,mag,low]

theorem left_copy (a : View) (v : Words) (hv : v.val = []) (fit : a.val.length < Usize.max) :
    shift_left_loop1 a v 0#usize ⦃ w => w.val.length = a.val.length ∧ mag w.val = mag a.val ⦄ := by
  unfold shift_left_loop1
  apply loop.spec_decr_nat (fun (_,i) => a.val.length-i.val) (fun (w,i) =>
    i.val ≤ a.val.length ∧ w.val.length = i.val ∧ mag w.val = low a.val i.val)
  · rintro ⟨w,i⟩ ⟨hi,len,e⟩
    simp only [shift_left_loop1.body]
    split
    · have inb : i.val < a.val.length := by scalar_tac
      step as ⟨x,hx⟩
      step as ⟨u,hu⟩
      step as ⟨j,hj⟩
      refine ⟨by omega,by simp [hu,len,hj],?_,by omega⟩
      rw [hu,mag_push,len,hj,low_succ _ _ inb,← hx,e]
    · have eq : i.val = a.val.length := by scalar_tac
      simp only [spec_ok]; exact ⟨len.trans eq,by rwa [eq] at e⟩
  · simp [hv,mag,low]

theorem normalize_left (a : View) (s : U64) (lt : s.val < 64) (fit : a.val.length < Usize.max) :
    shift_left a s ⦃ w => mag w.val = mag a.val * 2^s.val ∧
      (w.val.length = a.val.length ∨ (w.val.length = a.val.length+1 ∧ weight a.val.length ≤ mag w.val)) ⦄ := by
  unfold shift_left
  simp [core.slice.Slice.is_empty]
  split
  · rename_i h; simp [h,mag,low]
  step as ⟨i,hi⟩
  step as ⟨n,hn⟩
  step as ⟨j,hj⟩
  step as ⟨k,hk⟩
  have nz : n.val = 0 := by rw [hn,show i = 0#u64 by scalar_tac]; simp [UScalar.cast]; change (0 : BitVec System.Platform.numBits).toNat = 0; simp
  have ke : k.val = s.val := by scalar_tac
  step as ⟨l,hl⟩
  step as ⟨m,hm⟩
  have empty : shift_left_loop0 n (alloc.vec.Vec.with_capacity U64 m) 0#usize
      ⦃ w => w.val = [] ⦄ := by
    unfold shift_left_loop0
    rw [loop.eq_1]; simp [shift_left_loop0.body,nz,alloc.vec.Vec.with_capacity]
  apply spec_bind empty
  intro v hv
  split
  · have zero : s.val = 0 := by scalar_tac
    apply spec_mono (left_copy a v hv fit)
    rintro w ⟨len,e⟩; simp [zero,e,len]
  · apply spec_bind (left_bits a k (by scalar_tac) (by omega) v hv fit)
    rintro ⟨w,c⟩ ⟨len,e⟩
    simp only [ke] at len e
    simp
    split
    · rename_i zero; simp [zero] at e; simp [e,len]
    · have cp : 0 < c.val := by scalar_tac
      step as ⟨u,hu⟩
      rw [hu,mag_push,len,← e]
      refine ⟨rfl,Or.inr ⟨by simp [len],?_⟩⟩
      exact Nat.le_trans (Nat.le_mul_of_pos_left _ cp) (Nat.le_add_left _ _)


example : shift_left (alloc.vec.Vec.deref (alloc.vec.Vec.from [1#u64] (by simp; scalar_tac))) 63#u64
    ⦃ w => mag w.val = 2^63 ⦄ := by
  apply spec_mono (normalize_left _ _ (by scalar_tac) (by simp [alloc.vec.Vec.deref]; scalar_tac))
  rintro w ⟨e,_⟩; rw [e]; simp [alloc.vec.Vec.deref,mag,low]

end Cedar.Verified
