module
public import Verin.Verified.Exp.Squaring
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Exp
open Enclosure

open Real exponential

structure Evaluated (t : ℝ) (w n : Nat) (z : Integer × U64) : Prop where
  good : valid z.1
  small : (value z.1).natAbs < weight n
  approx : |(value z.1:ℝ) - 2^w * exp t| ≤ 2*z.2.val

theorem squaring (a b : M) (p : Words) (w s e : U64) (run : Exec) (hr : ready (some run))
    {t : ℝ} (ht : |t| ≤ 1/2) (cap : 2*count a + w.val/64+1 < Usize.max) (l : count b = count a)
    (initial : Rel w.val (exp (t/2^s.val)) (number a) e.val) : square a b p w s e run
    ⦃ success (Evaluated t w.val (count a)) ⦄ := by
  unfold square square_loop
  apply loop.spec_decr_nat (fun (_,_,_,i,_) => i.val) (fun (m,c,_,i,r) =>
    count m = count a ∧ count c = count a ∧ Rel w.val (exp (t/2^i.val)) (number m) r.val)
  · rintro ⟨m,c,v,i,r⟩ ⟨lm,lc,h⟩; simp only [square_loop.body]; split
    · have pos : 0 < i.val := by scalar_tac
      simp only [check_ok run hr,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      apply spec_bind (assign c m (lc.trans lm.symm)); intro d ed; subst d
      apply spec_bind (multiply_shift_spec m m w v rfl (by rwa [lm]))
      rintro ⟨z,u,q⟩ hz; cases z with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok _ =>
        obtain ⟨lu,eu⟩ := hz rfl; simp only at lu eu; simp
        take_ok (Exp.next_error r w) with f hf
        step as ⟨j,hj⟩
        have eq : exp (t/2^j.val) = exp (t/2^i.val) * exp (t/2^i.val) := by
          rw [← exp_add,show i.val = j.val+1 by omega,pow_succ]; congr 1; ring
        have lo := (half_bounds (scaled_half ht j.val)).1; rw [eq] at lo
        rw [eq]; exact ⟨lu.trans lm,lm,relative_step h (exp_pos _) lo eu hf.1 hf.2,by omega⟩
    · have eq : i.val = 0 := by scalar_tac
      simp only [eq,pow_zero,div_one,Rel] at h
      apply spec_bind (to_int m); rintro z ⟨hz,ez⟩
      simp only [spec_ok,success_ok]; refine ⟨hz,?_,?_⟩
      · rw [ez,Int.natAbs_natCast,← lm]; exact mag_bound _
      · rw [ez]; push_cast; exact h.trans (by rw [mul_comm]; gcongr; exact (half_bounds ht).2)
  · exact ⟨rfl,l,initial⟩
end Verin.Verified.Exp
