module
public import Cedar.Verified.Exp.Add
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Exp
open Enclosure

open limbs.Magnitude

theorem row (a : M) (l : Usize) (hl : l.val = a.limbs.val.length) (v : Words) (r : Usize) (f : U128)
    (fit : r.val + a.limbs.val.length < v.val.length) (hf : f.val < 2^64)
    (hc : clearFrom v.val (r.val + a.limbs.val.length)) :
    rows_loop0_loop0 a v l r f 0#u128 0#usize ⦃ p => p.1 = a ∧
      p.2.1.val.length = v.val.length ∧ clearFrom p.2.1.val (r.val + a.limbs.val.length) ∧ p.2.2.val < 2^64 ∧
      mag p.2.1.val + p.2.2.val * 2^(64*(r.val+a.limbs.val.length)) =
        mag v.val + mag a.limbs.val * f.val * 2^(64*r.val) ⦄ := by
  have size := v.property
  unfold rows_loop0_loop0
  apply loop.spec_decr_nat (fun (_,_,i) => a.limbs.val.length - i.val)
    (fun (w,c,i) => i.val ≤ a.limbs.val.length ∧ w.val.length = v.val.length ∧
      clearFrom w.val (r.val + a.limbs.val.length) ∧ c.val < 2^64 ∧
      mag w.val + c.val * 2^(64*(r.val+i.val)) = mag v.val + low a.limbs.val i.val * f.val * 2^(64*r.val))
  · rintro ⟨w,c,i⟩ ⟨hi,hw,clear,hc',e⟩
    simp only [rows_loop0_loop0.body]
    split
    · have lt : i.val < a.limbs.val.length := by scalar_tac
      step as ⟨x,hx⟩
      step as ⟨y,hy⟩
      have bound := Nat.mul_le_mul (show y.val ≤ 2^64-1 by scalar_tac) (show f.val ≤ 2^64-1 by omega)
      step as ⟨p,hp⟩
      step as ⟨j,hj⟩
      step as ⟨old,ho⟩
      step as ⟨o,oh⟩
      step as ⟨s,hs⟩
      step as ⟨t,ht⟩
      step as ⟨_,back,_,hb⟩
      step as ⟨d,hd⟩
      step as ⟨k,hk⟩
      step as ⟨l,hl⟩
      rw [Nat.shiftRight_eq_div_pow] at hk
      have digit : d.val + k.val * 2^64 = x.val * f.val + old.val + c.val := by
        have eq : y.val = x.val := by scalar_tac
        rw [← eq]; scalar_tac
      have changed := mag_set w.val j.val d (by omega)
      rw [← ho,hj] at changed
      have mul := congrArg (fun m => m * 2^(64*(r.val+i.val))) digit
      have next : 2^(64*(r.val+l.val)) = 2^64 * 2^(64*(r.val+i.val)) := by
        rw [← pow_add]; congr 1; omega
      have term : x.val * 2^(64*i.val) * f.val * 2^(64*r.val) =
          x.val * f.val * 2^(64*(r.val+i.val)) := by rw [Nat.mul_add,pow_add]; ring
      simp only [Nat.add_mul] at mul
      simp [hb,hw]
      refine ⟨by omega,clear_set _ _ _ _ (by omega) clear,by scalar_tac,?_,by omega⟩
      rw [hj,next,← Nat.mul_assoc k.val,hl,low_succ _ _ lt,← hx,Nat.add_mul,Nat.add_mul,term]
      omega
    · have eq : i.val = a.limbs.val.length := by scalar_tac
      rw [eq] at e
      simp only [spec_ok]; exact ⟨trivial,hw,clear,hc',e⟩
  · simp [hc,low]


theorem rows_spec (a b : M) (len : count a = count b) (v : Words)
    (hv : v.val = List.replicate (2*count a) 0#u64) : limbs.Magnitude.rows a b v
    ⦃ w => w.val.length = 2*count a ∧ mag w.val = number a * number b ⦄ := by
  have size := v.property; rw [hv,List.length_replicate] at size
  unfold count number digits at *
  unfold limbs.Magnitude.rows rows_loop0
  apply loop.spec_decr_nat (fun (_,_,i) => a.limbs.val.length - i.val)
    (fun (m,w,i) => m = b ∧ i.val ≤ a.limbs.val.length ∧ w.val.length = 2*a.limbs.val.length ∧
      clearFrom w.val (i.val+a.limbs.val.length) ∧ mag w.val = mag b.limbs.val * low a.limbs.val i.val)
  · rintro ⟨m,w,i⟩ ⟨em,hi,hw,clear,e⟩
    subst m; simp only [rows_loop0.body]
    split
    · have lt : i.val < a.limbs.val.length := by scalar_tac
      step as ⟨x,hx⟩; step as ⟨f,hf⟩
      have fe : f.val = x.val := by scalar_tac
      simp only [bne_iff_ne,ne_eq]
      split
      · apply spec_bind (row b a.limbs.len (by scalar_tac) w i f (by omega) (by scalar_tac) (by rw [← len]; exact clear))
        rintro ⟨m,u,c⟩ ⟨em,hu,cu,bc,eu⟩
        simp only at em; subst m; simp only at hu cu bc eu
        step as ⟨j,hj⟩; step as ⟨_,back,_,hb⟩; step as ⟨d,hd⟩; step as ⟨k,hk⟩
        have jval : j.val = i.val + a.limbs.val.length := by scalar_tac
        have de : d.val = c.val := by scalar_tac
        have changed := mag_set u.val j.val d (by omega)
        rw [cu _ (by omega) _,Nat.zero_mul,Nat.add_zero,de,jval,len,eu,e,fe] at changed
        simp only [hb,alloc.vec.Vec.set_val_eq,List.length_set]
        refine ⟨by omega,by omega,clear_set _ _ _ _ (by omega) ?_,?_,by omega⟩
        · intro m hm; exact cu m (by omega)
        · rw [jval,len,changed,hk,low_succ _ _ lt,← hx]; ring
      · step as ⟨k,hk⟩
        have z : x.val = 0 := by scalar_tac
        refine ⟨by omega,hw,?_,?_,by omega⟩
        · intro m hm; exact clear m (by omega)
        · rw [hk,low_succ _ _ lt,← hx,z,zero_mul,add_zero,e]
    · have eq : i.val = a.limbs.val.length := by scalar_tac
      rw [eq] at e; exact (spec_ok _).mpr ⟨hw,e.trans (Nat.mul_comm _ _)⟩
  · simp [hv,zero_mag,low]; intro j _ hj; simp
end Cedar.Verified.Exp
