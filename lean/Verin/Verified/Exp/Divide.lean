module
public import Verin.Verified.Exp.Words
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Exp
open Enclosure

open limbs.Magnitude

theorem divide_words (a : Words) (d : U64) (hd : 0 < d.val) :
    divide_loop a d 0#u128 a.len ⦃ z => z.val.length = a.val.length ∧ mag z.val = mag a.val / d.val ⦄ := by
  unfold divide_loop
  apply loop.spec_decr_nat (fun (_,_,i) => i.val) (fun (q,r,i) =>
    i.val ≤ a.val.length ∧ q.val.length = a.val.length ∧ r.val < d.val ∧
    (∀ j, j < i.val → ∀ h : j < q.val.length, ∀ h' : j < a.val.length, q.val[j] = a.val[j]) ∧
    mag q.val * d.val + r.val * weight i.val + low a.val i.val = mag a.val + low a.val i.val * d.val)
  · rintro ⟨q,r,i⟩ ⟨hi,lq,hr,hz,e⟩
    simp only [divide_loop.body]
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
      have xq := hz j.val (by omega) (by omega) (by omega)
      rw [← hx] at changed
      rw [xq] at hx
      simp only [hb,alloc.vec.Vec.set_val_eq,List.length_set]
      refine ⟨by omega,lq,by rw [hk]; exact Nat.mod_lt _ hd,?_,?_,by omega⟩
      · intro m hm hm'; rw [List.getElem_set_ne (by omega)]; exact hz _ (by omega) _
      rw [show i.val = j.val+1 by omega,weight_add,low_succ _ _ (by omega),← hx] at e
      unfold weight at *
      have t := congrArg (fun u => u * 2^(64*j.val)) digit
      have v := congrArg (fun u => u * d.val) changed
      ring_nf at t v e ⊢; omega
    · have eq : i.val = 0 := by scalar_tac
      simp only [spec_ok]; refine ⟨lq,?_⟩
      have z : mag q.val * d.val + r.val = mag a.val := by simpa [eq,weight,low] using e
      rw [← z,Nat.mul_comm (mag q.val),Nat.mul_add_div hd,Nat.div_eq_of_lt hr,Nat.add_zero]
  · simp [hd,mag,alloc.vec.Vec.len,Nat.add_comm]

theorem divide_spec (a : M) (d : U64) (hd : 0 < d.val) : divide a d
    ⦃ z => count z = count a ∧ number z = number a / d.val ⦄ := by
  unfold divide; apply spec_bind (divide_words a.limbs d hd); intro z h; exact (spec_ok _).mpr h

end Verin.Verified.Exp
