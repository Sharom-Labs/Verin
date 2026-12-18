module
public import Verin.Verified.Exp.Add
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Atan
open Enclosure Exp Real

open limbs.Magnitude

theorem small_loop (a : M) (f : U128) (hf : f.val < 2^64) :
    multiply_small_loop a f 0#u128 0#usize ⦃ p => p.1.val.length = count a ∧
      mag p.1.val + p.2.val * weight (count a) = number a * f.val ⦄ := by
  have bound := a.limbs.property
  unfold multiply_small_loop count number digits at *
  apply loop.spec_decr_nat (fun (_,_,i) => a.limbs.val.length - i.val)
    (fun (w,c,i) => i.val ≤ a.limbs.val.length ∧ w.limbs.val.length = a.limbs.val.length ∧ c.val < 2^64 ∧
      (∀ j, i.val ≤ j → ∀ h : j < a.limbs.val.length, w.limbs.val[j]? = some a.limbs.val[j]) ∧
      mag w.limbs.val + c.val * weight i.val + low a.limbs.val i.val =
        mag a.limbs.val + low a.limbs.val i.val * f.val)
  · rintro ⟨w,c,i⟩ ⟨hi,hw,hc,old,e⟩
    simp only [multiply_small_loop.body]; split
    · have lt : i.val < a.limbs.val.length := by scalar_tac
      step as ⟨x,hx⟩; step as ⟨u,hu⟩
      have b := Nat.mul_le_mul (show u.val ≤ 2^64-1 by scalar_tac) (show f.val ≤ 2^64-1 by omega)
      step as ⟨s,hs⟩; step as ⟨t,ht⟩; step as ⟨_,back,_,hb⟩
      step as ⟨d,hd⟩; step as ⟨k,hk⟩; step as ⟨j,hj⟩
      rw [Nat.shiftRight_eq_div_pow] at hk
      have digit : d.val + k.val * 2^64 = x.val*f.val + c.val := by scalar_tac
      have mul := congrArg (fun m => m * weight i.val) digit
      have changed := mag_set w.limbs.val i.val d (by omega)
      rw [← hx] at changed
      have ex := old i.val le_rfl lt
      rw [List.getElem?_eq_getElem (by omega),← hx,Option.some.injEq] at ex
      simp only [hb,alloc.vec.Vec.set_val_eq,List.length_set]
      refine ⟨by omega,hw,by scalar_tac,?_,?_,by omega⟩
      · intro l hl h; rw [List.getElem?_set_ne (by omega)]; exact old l (by omega) h
      rw [hj,weight_add,low_succ _ _ lt,← ex]
      unfold weight at *; ring_nf at e mul changed ⊢; omega
    · have eq : i.val = a.limbs.val.length := by scalar_tac
      rw [eq] at e; exact (spec_ok _).mpr ⟨hw,by simp only at e ⊢; unfold mag at *; omega⟩
  · simp [low]

theorem small (a : M) (f : U64) : multiply_small a f
    ⦃ p => p.1 = .Ok () → count p.2 = count a ∧ number p.2 = number a * f.val ⦄ := by
  unfold multiply_small; rw [show core.convert.num.FromU128U64.from f = UScalar.cast .U128 f by rfl]; step as ⟨u,hu⟩
  apply spec_bind (small_loop a u (by scalar_tac)); rintro ⟨v,c⟩ ⟨hv,e⟩
  simp [limbs.overflow]; split <;> simp_all [count,number,digits]
end Verin.Verified.Atan
