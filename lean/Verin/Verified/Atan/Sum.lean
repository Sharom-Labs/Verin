module
public import Verin.Verified.Atan.Recurrence
public import Verin.Verified.Atan.Small
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Atan
open Enclosure Exp Real

open constants
structure Approx (w : Nat) (x err : ℝ) (v : Integer) : Prop where
  good : valid v
  close : |(value v:ℝ)-2^w*x| ≤ err

set_option maxHeartbeats 1800000 in
theorem euler_loop (p d n : U64) (a b : M) (run : Exec) (hr : ready (some run))
    {x : ℝ} {w : Nat} (sp : p.val ≤ 7) (pd : 0 < d.val) (sd : d.val ≤ 512) (le : 2*p.val*p.val ≤ d.val)
    (hy : y x = (p.val:ℝ)*p.val/d.val) (sn : n.val ≤ 2*limit) (l : count a = count b)
    (first : |(number a:ℝ)-2^w*term 0 x| ≤ 2) (zero : number b = 0)
    (last : |2^w*partialSum n.val x-2^w*arctan x| ≤ 1) :
    euler_sum p d n a b run ⦃ success (fun z => Approx w (arctan x) z.2.val z.1 ∧ z.2.val ≤ 4*limit+1) ⦄ := by
  have lim := limit_eq
  unfold euler_sum euler_sum_loop
  apply loop.spec_decr_nat (fun (_,_,j) => n.val+1-j.val) (fun (u,v,j) =>
    1 ≤ j.val ∧ j.val ≤ n.val+1 ∧ count u = count v ∧
    |(number u:ℝ)-2^w*term (j.val-1) x| ≤ 2 ∧
    |(number v:ℝ)-2^w*partialSum (j.val-1) x| ≤ 2*↑(j.val-1:Nat))
  · rintro ⟨u,v,j⟩ ⟨pj,lj,lc,hu,hv⟩; simp only [euler_sum_loop.body]; split
    · have lt : j.val ≤ n.val := by scalar_tac
      simp only [check_ok run hr,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      mut_ok (Exp.add_spec v u lc.symm) with z hz
      step as ⟨i,hi⟩
      have bi := Nat.mul_le_mul (show i.val ≤ 2^26 by omega) sp
      step as ⟨f,hf⟩
      have bf := Nat.mul_le_mul (show f.val ≤ 2^29 by omega) sp
      step as ⟨g,hg⟩
      mut_ok (small u g) with r er
      step as ⟨k,hk⟩
      have bk := Nat.mul_le_mul (show k.val ≤ 2^27 by omega) sd
      step as ⟨m,hm⟩
      apply spec_bind (divide_spec r m (by rw [hm,hk]; positivity)); rintro t ⟨tl,te⟩
      step as ⟨j',ej⟩
      refine ⟨by omega,by omega,tl.trans (er.1.trans hz.1.symm),?_,?_,by omega⟩ <;>
        rw [show j'.val-1 = j.val-1+1 by omega]
      · apply step_term pd le hy w hu; rw [te,er.2,hg,hf,hm,hk,hi,Nat.sub_add_cancel pj]
      · exact step_sum hv hu hz.2
    · rw [show j.val-1 = n.val by scalar_tac] at hv
      apply spec_bind (Log.signed_int v false); rintro t ⟨ht,et⟩
      step as ⟨i,hi⟩; step as ⟨e,he⟩
      simp only [success_ok]; refine ⟨⟨ht,?_⟩,by omega⟩
      rw [et,he,hi]; simp only [signed,Bool.false_eq_true,ite_false,Int.cast_natCast]; push_cast
      exact (abs_sub_le _ _ _).trans (add_le_add hv last)
  · simp [first,zero,l,partialSum]
end Verin.Verified.Atan
