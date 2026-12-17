module
public import Cedar.Verified.Range
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic magnitude.multiplication
namespace Cedar.Verified

/-- Unvisited words still hold the original operand. The equation cancels
    their contribution without using truncated subtraction. -/
theorem single_loop (v : Words) (f : U64) (a : U128) (ha : a.val < 2^64)
    (room : v.val.length < Usize.max) :
    multiply_add_limb_loop v f a 0#usize ⦃ p => p.1.val.length = v.val.length ∧
      p.2.val < 2^64 ∧ mag p.1.val + p.2.val * weight v.val.length = mag v.val * f.val + a.val ⦄ := by
  unfold multiply_add_limb_loop
  apply loop.spec_decr_nat (fun (_,_,i) => v.val.length - i.val) (fun (w,c,i) =>
    i.val ≤ v.val.length ∧ w.val.length = v.val.length ∧ c.val < 2^64 ∧
    (∀ j, i.val ≤ j → w.val[j]? = v.val[j]?) ∧
    mag w.val + c.val * weight i.val + low v.val i.val =
      mag v.val + low v.val i.val * f.val + a.val)
  · rintro ⟨w,c,i⟩ ⟨hi,len,hc,tail,e⟩
    simp only [multiply_add_limb_loop.body]
    split
    · have lt : i.val < v.val.length := by scalar_tac
      step as ⟨x,hx⟩
      step as ⟨y,hy⟩
      step as ⟨g,hg⟩
      have bound := Nat.mul_le_mul (show y.val ≤ 2^64-1 by scalar_tac) (show g.val ≤ 2^64-1 by scalar_tac)
      step as ⟨p,hp⟩
      step as ⟨t,ht⟩
      step as ⟨_,back,_,hb⟩
      step as ⟨d,hd⟩
      step as ⟨k,hk⟩
      step as ⟨j,hj⟩
      rw [Nat.shiftRight_eq_div_pow] at hk
      have digit : d.val + k.val * 2^64 = x.val * f.val + c.val := by
        rw [← show y.val = x.val by scalar_tac,← show g.val = f.val by scalar_tac]; scalar_tac
      have changed := mag_set w.val i.val d (by omega)
      rw [← hx] at changed
      have xv : v.val[i.val] = x := by
        have h := tail i.val le_rfl
        simp [lt,show i.val < w.val.length by omega] at h
        exact h.symm.trans hx.symm
      simp [hb,len]
      refine ⟨by omega,by scalar_tac,?_,?_,by omega⟩
      · intro l hl; rw [List.getElem?_set_ne (by omega)]; exact tail l (by omega)
      rw [hj,low_succ _ _ lt,xv,weight_add]
      have mul := congrArg (fun m => m * weight i.val) digit
      change _ + x.val * weight i.val = _ + d.val * weight i.val at changed
      change _ + k.val * (weight i.val * 2^64) + (_ + x.val * weight i.val) =
        _ + (_ + x.val * weight i.val) * _ + _
      simp only [Nat.add_mul,Nat.mul_right_comm x.val (weight i.val),Nat.mul_comm (weight i.val) (2^64),← Nat.mul_assoc] at mul ⊢
      omega
    · have eq : i.val = v.val.length := by scalar_tac
      rw [eq] at e
      change _ + mag v.val = _ + mag v.val * f.val + _ at e
      simp only [spec_ok]; exact ⟨len,hc,by omega⟩
  · simp [low,weight,Nat.add_comm]; exact ha

theorem single_spec (v : Words) (f a : U64) (room : v.val.length < Usize.max) :
    multiply_add_limb v f a ⦃ w => normalized w.val ∧ mag w.val = mag v.val * f.val + a.val ⦄ := by
  unfold multiply_add_limb
  step as ⟨c,hc⟩
  apply spec_bind (single_loop v f c (by scalar_tac) room)
  rintro ⟨w,k⟩ ⟨len,hk,e⟩
  simp only at len hk e
  rw [show c.val = a.val by scalar_tac] at e
  simp
  split
  · rename_i h
    simp [h] at e
    simpa [e] using trim_all w
  · step as ⟨d,hd⟩
    step as ⟨u,hu⟩
    apply spec_mono (trim_all u)
    rintro z ⟨hz,ez⟩
    exact ⟨hz,by rw [ez,hu,mag_push,len,show d.val = k.val by scalar_tac]; exact e⟩

/-- The output prefix and pending carry equal the product of the input
    prefix. No input copy and no assumption that its high word is nonzero. -/
theorem limb_loop (v : View) (f : U64) (w : Words) (hw : w.val = []) :
    multiply_limb_loop v f w 0#u128 0#usize ⦃ p => p.1.val.length = v.val.length ∧
      p.2.val < 2^64 ∧ mag p.1.val + p.2.val * weight v.val.length = mag v.val * f.val ⦄ := by
  unfold multiply_limb_loop
  apply loop.spec_decr_nat (fun (_,_,i) => v.val.length-i.val) (fun (u,c,i) =>
    i.val ≤ v.val.length ∧ u.val.length = i.val ∧ c.val < 2^64 ∧
    mag u.val + c.val * weight i.val = low v.val i.val * f.val)
  · rintro ⟨u,c,i⟩ ⟨le,len,hc,e⟩
    simp only [multiply_limb_loop.body]
    split
    · have lt : i.val < v.val.length := by scalar_tac
      step as ⟨x,hx⟩; step as ⟨y,hy⟩; step as ⟨g,hg⟩
      have bound := Nat.mul_le_mul (show y.val ≤ 2^64-1 by scalar_tac) (show g.val ≤ 2^64-1 by scalar_tac)
      step as ⟨p,hp⟩; step as ⟨t,ht⟩; step as ⟨d,hd⟩
      step as ⟨z,hz⟩; step as ⟨k,hk⟩; step as ⟨j,hj⟩
      rw [Nat.shiftRight_eq_div_pow] at hk
      have digit : d.val + k.val * 2^64 = x.val * f.val + c.val := by
        rw [← show y.val = x.val by scalar_tac,← show g.val = f.val by scalar_tac]; scalar_tac
      refine ⟨by omega,by simp [hz,len,hj],by scalar_tac,?_,by omega⟩
      rw [hz,mag_push,hj,len,low_succ _ _ lt,← hx,weight_add]
      change mag u.val + d.val * weight i.val + k.val * (weight i.val * 2^64) = _
      rw [Nat.add_mul (low _ _),← e]
      calc
        _ = mag u.val + (d.val + k.val * 2^64) * weight i.val := by ring
        _ = _ := by rw [digit]; unfold weight; ring
    · have eq : i.val = v.val.length := by scalar_tac
      rw [eq] at e
      simp only [spec_ok]; exact ⟨by omega,hc,e⟩
  · simp [hw,low,mag]

theorem limb_spec (a : View) (f : U64) (room : a.val.length < Usize.max) :
    multiply_limb a f ⦃ w => normalized w.val ∧ mag w.val = mag a.val * f.val ⦄ := by
  unfold multiply_limb; split
  · rename_i eq; subst f; simp [normalized,mag,low]
  step as ⟨n,hn⟩
  apply spec_bind (limb_loop a f _ (by simp [alloc.vec.Vec.with_capacity]))
  rintro ⟨w,k⟩ ⟨len,hk,e⟩
  simp only at len hk e
  simp; split
  · rename_i h; simp [h] at e; simpa [e] using trim_all w
  · step as ⟨d,hd⟩; step as ⟨u,hu⟩
    apply spec_mono (trim_all u)
    rintro z ⟨hz,ez⟩; exact ⟨hz,by rw [ez,hu,mag_push,len,show d.val = k.val by scalar_tac]; exact e⟩

end Cedar.Verified
