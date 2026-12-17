module
public import Cedar.Verified.Floor
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic magnitude.division
namespace Cedar.Verified

theorem word_loop (a : View) (d : U64) (hd : 0 < d.val) (v : Words)
    (hv : v.val = List.replicate a.val.length 0#u64) :
    divide_by_limb_loop a d v 0#u128 a.len ⦃ p => p.2.val < d.val ∧
      mag p.1.val * d.val + p.2.val = mag a.val ⦄ := by
  unfold divide_by_limb_loop
  apply loop.spec_decr_nat (fun (_,_,i) => i.val) (fun (q,r,i) =>
    i.val ≤ a.val.length ∧ q.val.length = a.val.length ∧ r.val < d.val ∧
    (∀ j, j < i.val → ∀ h : j < q.val.length, q.val[j].val = 0) ∧
    mag q.val * d.val + r.val * weight i.val + low a.val i.val = mag a.val)
  · rintro ⟨q,r,i⟩ ⟨hi,lq,hr,hz,e⟩
    simp only [divide_by_limb_loop.body]
    split
    · step as ⟨j,hj⟩
      step as ⟨s,hs⟩
      step as ⟨x,hx⟩
      step as ⟨y,hy⟩
      step as ⟨t,ht⟩
      step as ⟨f,hf⟩
      step as ⟨u,hu⟩
      step as ⟨_,back,_,hb⟩
      step as ⟨z,hz'⟩
      step as ⟨g,hg⟩
      step as ⟨k,hk⟩
      have se : s.val = r.val <<< 64 := by
        rw [hs,Nat.mod_eq_of_lt]; rw [Nat.shiftLeft_eq]; scalar_tac
      clear hs
      have te : t.val = r.val * 2^64 + x.val := by
        have h : (s ||| y).val = s.val ||| y.val := by
          change (s.bv ||| y.bv).toNat = _; rw [BitVec.toNat_or]; rfl
        rw [ht,h,se,show y.val = x.val by scalar_tac,← Nat.shiftLeft_add_eq_or_of_lt
          (show x.val < 2^64 by scalar_tac),Nat.shiftLeft_eq]
      rw [show f.val = d.val by scalar_tac] at hu
      rw [show g.val = d.val by scalar_tac] at hk
      have ub : u.val < 2^64 := by
        rw [hu,Nat.div_lt_iff_lt_mul hd]; scalar_tac
      have ze : z.val = u.val := by scalar_tac
      have digit : z.val * d.val + k.val = r.val * 2^64 + x.val := by
        rw [ze,hu,hk,Nat.div_add_mod' _ _,te]
      have changed := mag_set q.val j.val z (by omega)
      rw [hz _ (by omega) _,Nat.zero_mul,Nat.add_zero] at changed
      simp only [hb,alloc.vec.Vec.set_val_eq,List.length_set]
      refine ⟨by omega,lq,by rw [hk]; exact Nat.mod_lt _ hd,?_,?_,by omega⟩
      · intro m hm hm'; rw [List.getElem_set_ne (by omega)]; exact hz _ (by omega) _
      rw [show i.val = j.val+1 by omega,weight_add,low_succ _ _ (by omega),← hx] at e
      rw [changed,← e]
      change (_ + z.val * weight j.val) * _ + _ + _ = _ + r.val * (weight j.val * 2^64) +
        (_ + x.val * weight j.val)
      calc
        _ = mag q.val * d.val + (z.val*d.val+k.val)*weight j.val + low a.val j.val := by ring
        _ = _ := by rw [digit]; ring
    · have eq : i.val = 0 := by scalar_tac
      simp only [spec_ok]; exact ⟨hr,by simpa [eq,weight,low] using e⟩
  · simp [hv,zero_mag,hd]; rfl

theorem word_spec (a : View) (d : U64) (hd : 0 < d.val) :
    divide_by_limb a d ⦃ p => normalized p.1.val ∧ p.2.val < d.val ∧
      mag p.1.val * d.val + p.2.val = mag a.val ⦄ := by
  unfold divide_by_limb magnitude.zeroed
  dsimp only
  apply spec_bind (alloc.vec.from_elem_global_spec _ _ _ rfl)
  rintro v ⟨hv,_⟩
  apply spec_bind (word_loop a d hd v (by simpa using hv))
  rintro ⟨q,r⟩ ⟨hr,e⟩
  simp only at hr e
  apply spec_bind (trim_all q)
  rintro u ⟨hn,eu⟩
  step as ⟨k,hk⟩
  exact ⟨hn,by scalar_tac,by rw [eu,show k.val = r.val by scalar_tac,e]⟩

def divided (a b : Nat) (res : core.result.Result (Words × Words) cedar_execution.interrupt.Interrupt) :=
  ∃ q r, res = .Ok (q,r) ∧ normalized q.val ∧ normalized r.val ∧
    mag r.val < b ∧ mag q.val * b + mag r.val = a

/-- The two exits before Knuth normalization. -/
theorem divide_short (a b : View) (ha : normalized a.val) (hb : normalized b.val)
    (pos : 0 < mag b.val) (short : mag a.val < mag b.val ∨ b.val.length = 1) (run : Run) :
    divide a b run ⦃ divided (mag a.val) (mag b.val) ⦄ := by
  unfold divide
  apply spec_bind (magnitude_compare_spec a b ha hb)
  intro o ho
  by_cases lt : mag a.val < mag b.val
  · rw [compare_lt_iff_lt.mpr lt] at ho
    simp [ho,magnitude.is_less]
    apply spec_bind (copy_spec a 0#usize a.len (by scalar_tac) (by scalar_tac))
    rintro v ⟨hn,_,e⟩
    simp [weight,low] at e
    change mag v.val = mag a.val at e
    simp only [spec_ok]
    exact ⟨_,v,rfl,by simp [normalized],hn,by rwa [e],by rw [e]; simp [mag,low]⟩
  · have one := short.resolve_left lt
    have ne : o ≠ .lt := by rw [ho,Ne,compare_lt_iff_lt]; exact lt
    have no : magnitude.is_less o = ok false := by cases o <;> simp_all [magnitude.is_less]
    have len : b.len = 1#usize := by scalar_tac
    simp [no,len]
    step as ⟨x,hx⟩
    have xe : x.val = mag b.val := by rw [mag_one one]; simp [hx]
    apply spec_bind (word_spec a x (by omega))
    rintro ⟨q,r⟩ ⟨nq,hr,e⟩
    simp only at hr e
    rw [xe] at hr e
    simp
    split
    · rename_i zero
      simp only [spec_ok]
      exact ⟨q,_,rfl,nq,by simp [normalized],by simpa [mag,low] using pos,by simpa [zero,mag,low] using e⟩
    · step as ⟨v,hv⟩
      exact ⟨q,v,rfl,nq,by simp [normalized,hv]; scalar_tac,
        by simpa [hv,mag,low] using hr,by simpa [hv,mag,low] using e⟩

end Cedar.Verified
