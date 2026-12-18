module
public import Verin.Verified.Exp.Divide
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Exp
open Enclosure

open limbs.Magnitude

theorem add_words (a b : M) (len : count a = count b) : add_loop a b 0#u128 0#usize
    ⦃ p => p.1.val.length = count b ∧ mag p.1.val + p.2.val * weight (count b) = number a + number b ⦄ := by
  have bound := b.limbs.property
  unfold add_loop count number digits at *
  apply loop.spec_decr_nat (fun (_,_,i) => b.limbs.val.length - i.val)
    (fun (w,c,i) => i.val ≤ b.limbs.val.length ∧ w.limbs.val.length = b.limbs.val.length ∧ c.val ≤ 1 ∧
      mag w.limbs.val + c.val * weight i.val = mag a.limbs.val + low b.limbs.val i.val)
  · rintro ⟨w,c,i⟩ ⟨hi,hw,hc,e⟩
    simp only [add_loop.body]
    split
    · have lt : i.val < b.limbs.val.length := by scalar_tac
      step as ⟨x,hx⟩; step as ⟨u,hu⟩; step as ⟨y,hy⟩; step as ⟨v,hv⟩
      step as ⟨s,hs⟩; step as ⟨t,ht⟩; step as ⟨_,back,_,hb⟩
      step as ⟨d,hd⟩; step as ⟨k,hk⟩; step as ⟨j,hj⟩
      rw [Nat.shiftRight_eq_div_pow] at hk
      have digit : d.val + k.val * 2^64 = x.val + y.val + c.val := by scalar_tac
      have mul := congrArg (fun m => m * weight i.val) digit
      have changed := mag_set w.limbs.val i.val d (by omega)
      rw [← hx] at changed
      simp only [hb,alloc.vec.Vec.set_val_eq,List.length_set]
      refine ⟨by omega,hw,by scalar_tac,?_,by omega⟩
      rw [hj,weight_add,low_succ _ _ lt,← hy]
      unfold weight at *; ring_nf at e mul changed ⊢; omega
    · have eq : i.val = b.limbs.val.length := by scalar_tac
      rw [eq] at e; exact (spec_ok _).mpr ⟨hw,e⟩
  · simp [len,low]

theorem add_spec (a b : M) (len : count a = count b) : add a b
    ⦃ p => p.1 = .Ok () → count p.2 = count b ∧ number p.2 = number a + number b ⦄ := by
  unfold add; apply spec_bind (add_words a b len); rintro ⟨v,c⟩ ⟨hv,e⟩
  simp [limbs.overflow]; split <;> simp_all [count,number,digits]
end Verin.Verified.Exp
