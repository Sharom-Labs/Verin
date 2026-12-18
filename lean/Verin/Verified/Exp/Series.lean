module
public import Verin.Verified.Exp.Accumulator
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Exp
open Enclosure

open exponential

structure Series (n w : Nat) (u : ℝ) (s : S) (a : M) (j : Nat) : Prop where
  width : count a = n
  size : Sized n s
  term : |(number a:ℝ) - 2^w * (|u|^j / j.factorial)| ≤ 2
  sum : |(difference s:ℝ) - 2^w * partialExp u (j+1)| ≤ 2*j

theorem Series.next {n w u s a j} (h : Series n w u s a j) {t : S} {b : M} {neg z : Bool}
    (sz : Sized n t) (l : count b = n) (e : difference t = difference s + signed z (number b))
    (hn : neg = decide (u < 0)) (hz : z = (neg && decide ((j+1)%2 = 1)))
    (term : |(number b:ℝ) - 2^w * (|u|^(j+1) / (j+1).factorial)| ≤ 2) : Series n w u t b (j+1) := by
  refine ⟨l,sz,term,?_⟩
  have prev := h.sum; unfold partialExp at prev ⊢
  rw [e,Int.cast_add,Finset.sum_range_succ _ (j+1),mul_add,add_sub_add_comm,Nat.cast_add,Nat.cast_one]
  apply (abs_add_le _ _).trans; linarith [add_le_add prev (sign_term u (j+1) w (number b) neg z hn hz term)]

theorem check_ok (run : Exec) (hr : ready (some run)) : check run = ok (.Ok ()) := by
  change verin_execution.run.Run.check run = ok (.Ok ()) at hr
  simp [check,hr,core.result.Result.Insts.CoreOpsTry.branch]

macro "mut_ok " h:term " with " v:ident hv:ident : tactic =>
  `(tactic| (apply spec_bind $h; rintro ⟨r,$v⟩ $hv; cases r
             case Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
               core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
             replace $hv := $hv rfl
             simp))

set_option maxHeartbeats 1400000 in
theorem series_spec {n w u s a} (h : Series n w u s a 0) (p : Words) (arg : M) (neg : Bool)
    (shift terms : U64) (run : Exec) (hr : ready (some run)) (cap : 2*n+shift.val/64+1 < Usize.max)
    (l : count arg = n) (hn : neg = decide (u < 0)) (hu : |u| ≤ 1/2)
    (e : (number arg:ℝ)/2^shift.val = |u|) : taylor s a p arg neg shift terms run
    ⦃ success (fun z => Series n w u z.1 z.2.1 terms.val) ⦄ := by
  unfold taylor taylor_loop
  apply loop.spec_decr_nat (fun (_,_,_,j) => terms.val-j.val) (fun (v,b,_,j) =>
    j.val ≤ terms.val ∧ Series n w u v b j.val)
  · rintro ⟨v,b,q,j⟩ ⟨le,hv⟩; simp only [taylor_loop.body]; split
    · have lt : j.val < terms.val := by scalar_tac
      step as ⟨k,hk⟩
      simp only [check_ok run hr,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      apply spec_bind (multiply_shift_spec b arg shift q (hv.width.trans l.symm) (by rw [hv.width]; exact cap))
      rintro ⟨r,c,buf⟩ hc; cases r with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok token =>
        cases token; obtain ⟨lc,ec⟩ := hc rfl; simp only at lc ec
        simp
        apply spec_bind (divide_spec c k (by omega)); rintro d ⟨ld,ed⟩
        have ln := ld.trans (lc.trans hv.width)
        have td := term_step hu hv.term e (b := number d) (by rw [ed,ec,hk])
        split
        · rename_i pos; step as ⟨i,hi⟩
          mut_ok (accumulate v d (decide (i = 1#u64)) hv.size ln) with m hm
          refine ⟨by omega,?_,by omega⟩; rw [hk]
          apply hv.next hm.1 ln hm.2 hn _ td; simp [pos]; scalar_tac
        · rename_i no; mut_ok (accumulate v d false hv.size ln) with m hm
          refine ⟨by omega,?_,by omega⟩; rw [hk]
          exact hv.next hm.1 ln hm.2 hn (by simp [no]) td
    · have eq : j.val = terms.val := by scalar_tac
      rw [eq] at hv; simp [hv]
  · exact ⟨Nat.zero_le _,h⟩
end Verin.Verified.Exp
