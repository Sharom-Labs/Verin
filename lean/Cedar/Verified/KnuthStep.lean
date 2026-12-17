module
public import Cedar.Verified.Top
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic magnitude.division
namespace Cedar.Verified

-- Aeneas duplicates the inner loops on the two sides of the checkpoint.
theorem same_estimate : divide_loop0_loop3 = divide_loop0_loop0 := rfl
theorem same_submul : divide_loop0_loop4 = divide_loop0_loop1 := rfl
theorem same_addback : divide_loop0_loop5 = divide_loop0_loop2 := rfl

def untouched (q : Words) (n : Nat) := ∀ j, j < n → ∀ h : j < q.val.length, q.val[j].val = 0

theorem write_digit (q q' : Words) (s : Usize) (z : U64) (fit : s.val < q.val.length)
    (zero : untouched q (s.val+1)) (set : q'.val = q.val.set s.val z) :
    q'.val.length = q.val.length ∧ untouched q' s.val ∧
    mag q'.val = mag q.val + z.val*weight s.val := by
  have e := mag_set q.val s.val z fit
  rw [zero _ (by omega) _,Nat.zero_mul,Nat.add_zero] at e
  refine ⟨by simp [set],?_,by rw [set]; exact e⟩
  unfold untouched; rw [set]
  intro j hj inb
  simp only [List.length_set] at inb
  rw [List.getElem_set_ne (by omega)]; exact zero _ (by omega) _

set_option maxHeartbeats 1200000 in
theorem knuth_step (run : Run) (hr : ready run) (shift : U64) (d : Words) (l : Usize)
    (v w : U128) (every : Usize) (r q : Words) (i : Usize) (pos : 0 < i.val)
    (len : d.val.length = l.val) (two : 2 ≤ l.val) (fit : i.val+l.val ≤ r.val.length)
    (top : v.val = digitAt d.val (l.val-1)) (next : w.val = digitAt d.val (l.val-2))
    (high : 2^63 ≤ v.val) (small : mag r.val < mag d.val * weight i.val)
    (room : i.val ≤ q.val.length) (zero : untouched q i.val) :
    divide_loop0.body run shift d l v w every r q i ⦃ out => ∃ (u b : Words) (s : Usize),
      out = .cont (u,b,s) ∧ s.val+1 = i.val ∧ u.val.length = r.val.length ∧
      b.val.length = q.val.length ∧ untouched b s.val ∧ mag u.val < mag d.val * weight s.val ∧
      mag b.val * mag d.val + mag u.val = mag q.val * mag d.val + mag r.val ⦄ := by
  have size := r.property
  unfold ready at hr
  simp only [divide_loop0.body,ite_eq_left (show i > 0#usize by scalar_tac)]
  step as ⟨s,hs⟩
  have si : s.val+1 = i.val := by omega
  rw [← si] at zero small
  rw [weight_add,← Nat.mul_assoc,Nat.mul_comm _ (weight 1)] at small
  have p := make_preview d r l.val s.val v w len two (by omega) top next high small
  have clr : clearFrom r.val (s.val+l.val+1) := by
    apply clear_bound
    have le := Nat.mul_lt_mul_of_pos_right (mag_bound d.val) (weight_pos s.val)
    rw [len,← weight_add,Nat.add_comm] at le
    rw [weight_add,Nat.mul_comm]; exact small.trans (Nat.mul_lt_mul_of_pos_left le (weight_pos _))
  simp [core.num.Usize.is_multiple_of,UScalar.is_multiple_of,hr,
    core.result.Result.Insts.CoreOpsTry.branch,same_estimate,same_submul,same_addback]
  step as ⟨j,hj⟩
  step as ⟨x,hx⟩
  step as ⟨a,ha⟩
  step as ⟨b,hb⟩
  step as ⟨k,hk⟩
  step as ⟨y,hy⟩
  step as ⟨c,hc⟩
  step as ⟨t,ht⟩
  have te := concat_digits a b c t y (by scalar_tac) hb hc ht
  have tx : a.val = digitAt r.val (s.val+l.val) := by
    rw [← hj]; simp [digitAt,show j.val < r.val.length by omega]; scalar_tac
  have ty : y.val = digitAt r.val (s.val+l.val-1) := by
    simp [digitAt,← hj,← hk,show k.val < r.val.length by omega,hy]
  rw [tx,ty] at te
  clear hb ht
  step as ⟨g,hg⟩
  step as ⟨m,hm⟩
  apply spec_bind (correct_digit r l s v w g m _ _ _ _ (by omega) two p (by rw [hg,te]) (by rw [hm,te]))
  rintro f ⟨⟨fb,up,lo⟩,_⟩
  apply spec_bind (submul d r l s f len.symm (by omega) clr fb)
  rintro ⟨u,h,o⟩ ⟨lu,cu,bd,sub⟩
  simp only at lu cu bd sub
  step as ⟨n,hn⟩
  step as ⟨j',hj'⟩
  step as ⟨x',hx'⟩
  step as ⟨a',ha'⟩
  rw [← hn,← hj',Nat.mul_assoc f.val] at sub
  rw [← hj'] at cu
  apply spec_bind (sub_top u j' a' n (by omega) (by scalar_tac) (by omega) cu)
  rintro u' ⟨lu',cu',e⟩
  split
  · rename_i bad
    simp [bad] at e
    have neg : mag r.val < f.val * (mag d.val * weight s.val) := by omega
    have fp : 0 < f.val := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at neg
    step as ⟨g',hg'⟩
    rw [hj'] at cu'
    apply spec_bind (add_back d u' l s len.symm (by omega) cu')
    rintro ⟨r',carry⟩ ⟨lr',cr',bc,add⟩
    simp only at lr' cr' bc add
    step as ⟨j'',hj''⟩
    step as ⟨x'',hx''⟩
    step as ⟨a'',ha''⟩
    step as ⟨sum,hsum⟩
    step as ⟨_,back,_,br⟩
    step as ⟨z,hz⟩
    step as ⟨_,put,_,bq⟩
    step as ⟨digit,hd⟩
    rw [← hj''] at cr' add
    have carry_eq := top_carry r' j'' a'' carry z (by omega) (by scalar_tac) bc cr'
      (by scalar_tac) (by rw [show j'' = j' by scalar_tac] at *; omega)
    rw [br]
    obtain ⟨bl,bz,be⟩ := write_digit q (put digit) s digit (by omega) zero (by simp [bq])
    refine ⟨_,_,_,rfl,si,by simp; omega,bl,bz,?_,?_⟩
    · rw [alloc.vec.Vec.set_val_eq]; rw [hj''] at carry_eq add ⊢; rw [hj'] at e sub; omega
    · rw [alloc.vec.Vec.set_val_eq]; have de : f.val = digit.val+1 := by scalar_tac
      rw [de,Nat.succ_mul] at sub
      rw [be,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (weight s.val)]
      rw [hj''] at carry_eq add ⊢; rw [hj'] at e sub; omega
  · rename_i good
    simp [good] at e
    step as ⟨_,put,_,bq⟩
    step as ⟨digit,hd⟩
    obtain ⟨bl,bz,be⟩ := write_digit q (put digit) s digit (by omega) zero (by simp [bq])
    refine ⟨_,_,_,rfl,si,by omega,bl,bz,?_,?_⟩
    · rw [Nat.succ_mul] at up; omega
    · rw [be,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (weight s.val),show digit.val = f.val by scalar_tac]; omega

end Cedar.Verified
