module
public import Verin.Verified.Exp.Rows
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Exp
open Enclosure

open limbs.Magnitude

def cut (xs : List U64) (k s : Nat) := low xs k + digitAt xs k % 2^s * weight k

theorem cut_bound (xs : List U64) (k s : Nat) : cut xs k s < 2^s * weight k := by
  have b : low xs k < weight k := by
    by_cases h : k ≤ xs.length
    · exact low_bound _ _ h
    exact (low_le xs k).trans_lt ((mag_bound xs).trans_le (weight_mono (by omega)))
  have t := Nat.mul_le_mul_right (weight k) (Nat.mod_lt (digitAt xs k) (Nat.two_pow_pos s))
  rw [Nat.succ_mul] at t; unfold cut; omega

theorem load (a : View) (i : Usize) :
    (if i < a.len then a.index_usize i else ok 0#u64) ⦃ d => d.val = digitAt a.val i.val ⦄ := by
  split
  · step as ⟨x,hx⟩; simp [digitAt,hx,show i.val < a.val.length by scalar_tac]
  · simp [digitAt,List.getElem?_eq_none (show a.val.length ≤ i.val by scalar_tac)]

theorem combine (u y : U64) (s : U32) (lt : s.val < 64) :
    (if s = 0#u32 then ok u else do
      let x ← u >>> s
      let k ← 64#u32 - s
      let z ← y <<< k
      ok (x ||| z)) ⦃ d => d.val * 2^s.val + u.val % 2^s.val = u.val + y.val % 2^s.val * 2^64 ⦄ := by
  split
  · subst s; simp [Nat.mod_one]
  step as ⟨x,hx⟩; step as ⟨k,hk⟩; step as ⟨z,hz⟩
  rw [Nat.shiftRight_eq_div_pow] at hx
  have pow : 2^k.val * 2^s.val = 2^64 := by rw [← pow_add,show k.val+s.val = 64 by omega]
  have small : x.val < 2^k.val := by rw [hx,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),pow]; scalar_tac
  have comm : (x ||| z).val = (z ||| x).val := by
    change (x.bv ||| z.bv).toNat = (z.bv ||| x.bv).toNat; rw [BitVec.or_comm]
  rw [comm,merge_bits y x z k.val (by scalar_tac) small hz,show 64-k.val = s.val by omega,
    Nat.add_mul,Nat.mul_assoc,pow,hx,Nat.add_assoc,Nat.div_add_mod',Nat.add_comm]

theorem shift_loop (v : Words) (a : View) (n k : Usize) (s : U32) (lt : s.val < 64)
    (fit : n.val + k.val < Usize.max) (len : v.val.length = n.val) :
    shift_product_loop v a n k s 0#usize ⦃ w => w.val.length = n.val ∧
      mag w.val * (2^s.val * weight k.val) + cut a.val k.val s.val = cut a.val (n.val+k.val) s.val ⦄ := by
  unfold shift_product_loop
  apply loop.spec_decr_nat (fun (_,i) => n.val - i.val) (fun (w,i) =>
    i.val ≤ n.val ∧ w.val.length = n.val ∧
    low w.val i.val * (2^s.val * weight k.val) + cut a.val k.val s.val = cut a.val (i.val+k.val) s.val)
  · rintro ⟨w,i⟩ ⟨le,l,e⟩; simp only [shift_product_loop.body]
    split
    · have h : i.val < n.val := by scalar_tac
      step as ⟨r,hr⟩; apply spec_bind (load a r); intro u hu
      step as ⟨j,hj⟩; apply spec_bind (load a j); intro y hy
      apply spec_bind (combine u y s lt); intro d hd
      step as ⟨_,back,_,hb⟩; step as ⟨m,hm⟩
      simp only [hb,alloc.vec.Vec.set_val_eq,List.length_set]
      refine ⟨by omega,l,?_,by omega⟩
      have p := low_prefix (w.val.set i.val d) i.val
      rw [List.take_set_of_le (by omega),low_prefix] at p
      rw [hm,low_succ _ _ (by simp; omega),List.getElem_set_self,← p,
        show i.val+1+k.val = r.val+1 by omega]
      rw [← hr] at e
      unfold cut at e ⊢
      rw [low,weight_add,← hj,← hy]
      rw [← hu] at e
      have t := congrArg (fun x => x * weight r.val) hd
      rw [hr,weight_add] at e t
      unfold digitAt at hu; rw [← hu,hr,weight_add]
      rw [show 2^(64*(i.val+k.val)) = weight i.val * weight k.val from weight_add _ _]
      unfold weight at *; ring_nf at t e ⊢; omega
    · have eq : i.val = n.val := by scalar_tac
      rw [eq] at e; exact (spec_ok _).mpr ⟨l,by rwa [mag,l]⟩
  · simp [len,low]
end Verin.Verified.Exp
