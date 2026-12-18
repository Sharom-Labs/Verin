module
public import Verin.Verified.Exp.LogSeries
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Exp
open Enclosure

open constants Real

theorem log_term_spec (a b c : M) (j : U64) (run : Exec) (hr : ready (some run))
    (la : count a = count c) (lb : count b = count c) (sj : j.val ≤ 2*limit) : log_term a b c j run
    ⦃ p => p.1 = .Ok () → count p.2.1 = count c ∧ count p.2.2 = count c ∧
      number p.2.1 = number a + number c / (2*j.val+1) ⦄ := by
  have := limit_eq
  change verin_execution.run.Run.check run = ok (.Ok ()) at hr
  simp only [log_term,hr,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,limbs.Magnitude.divide_from]
  step as ⟨i,hi⟩; step as ⟨d,hd⟩
  apply spec_bind (assign b c lb); intro z e; subst z
  apply spec_bind (divide_spec c d (by scalar_tac)); rintro y ⟨ly,ey⟩
  apply spec_bind (add_spec a y (la.trans ly.symm)); rintro ⟨r,v⟩ h
  apply (spec_ok _).mpr; intro ok; obtain ⟨l,e⟩ := h ok
  refine ⟨l.trans ly,ly,?_⟩; simp only at e ⊢; rw [e,ey,hd,hi]

theorem log_finish (w : Nat) (terms : U64) (z : Integer) (hz : valid z) (rz : room z)
    (pos : 0 ≤ value z) (h : |(value z:ℝ) - 2^(w+32+1)*logSum terms.val| ≤ terms.val)
    (stop : w+32 ≤ 3*terms.val) (small : terms.val ≤ 2*limit) (e : U64) :
    truncate z e 32#u64 ⦃ success (LogApprox w 2) ⦄ := by
  have bound := (abs_sub_le _ _ _).trans (add_le_add h (log_tail _ _ stop))
  have hl : LogApprox (w+32) (terms.val+1) z := ⟨hz,pos,bound⟩
  have le : 1 + ((terms.val:ℝ)+1)/2^32 ≤ 2 := by
    have lim := limit_eq; have : (terms.val:ℝ) ≤ 33554432 := by exact_mod_cast (show terms.val ≤ 33554432 by omega)
    linarith
  unfold truncate; step as ⟨i,hi⟩; split
  · simp
  apply spec_bind (drop_guard hl rz _ rfl); intro u hu; simp only [spec_ok,success_ok]
  exact ⟨hu.good,hu.pos,hu.close.trans le⟩

theorem log_loop (run : Exec) (hr : ready (some run)) (w : Nat) (N : U64)
    (stop : w+32 ≤ 3*N.val) (small : N.val ≤ 2*limit) (p z : M) (cap : count z < Usize.max)
    (l : count p = count z) (ep : number p = powerTerm (w+32) 0) (ez : number z = 0) :
    compute_logarithm_of_two_loop run N p z z 0#u64 ⦃ success (LogApprox w 2) ⦄ := by
  have := limit_eq; unfold compute_logarithm_of_two_loop
  apply loop.spec_decr_nat (fun (_,_,_,j) => N.val - j.val) (fun (a,b,c,j) =>
    j.val ≤ N.val ∧ count a = count z ∧ count b = count z ∧ count c = count z ∧
    number a = powerTerm (w+32) j.val ∧ |(number c:ℝ) - 2^(w+32+1)*logSum j.val| ≤ j.val)
  · rintro ⟨a,b,c,j⟩ ⟨le,la,lb,lc,ea,ec⟩; simp only [compute_logarithm_of_two_loop.body]; split
    · have lt : j.val < N.val := by scalar_tac
      apply spec_bind (log_term_spec c b a j run hr (lc.trans la.symm) (lb.trans la.symm) (by omega))
      rintro ⟨r,m,d⟩ hm; cases r with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok _ =>
        obtain ⟨lm,ld,em⟩ := hm rfl; simp only at lm ld em; simp [core.result.Result.Insts.CoreOpsTry.branch]
        apply spec_bind (divide_spec a 9#u64 (by decide)); rintro q ⟨lq,eq⟩
        step as ⟨k,hk⟩
        refine ⟨by omega,lq.trans la,ld.trans la,lm.trans la,?_,?_,by omega⟩
        · rw [eq,ea,hk]; exact log_power _ _
        · rw [hk]; exact log_step ec (by rw [em,ea])
    · have eq : j.val = N.val := by scalar_tac
      rw [eq] at ec
      apply spec_bind (to_int c); rintro v ⟨hv,ev⟩
      step as ⟨i,hi⟩; step as ⟨k,hk⟩
      apply spec_bind (log_finish w N v hv (room_mag (lc.trans_lt cap) hv ev) (by rw [ev]; positivity)
        (by rw [ev]; push_cast; exact ec) stop small k); intro r h; exact (spec_ok _).mpr h
  · simp [l,ep,ez,logSum]

theorem compute_log_two (w : U64) (hw : w.val ≤ limit) (run : Exec) (hr : ready (some run)) :
    compute_logarithm_of_two w run ⦃ success (LogApprox w.val 2) ⦄ := by
  have := limit_eq; have := space; unfold compute_logarithm_of_two
  step as ⟨k,hk⟩; step as ⟨i,hi⟩; step as ⟨t,ht⟩
  apply spec_bind (width k (by omega)); intro n hn
  step as ⟨j,hj⟩
  apply spec_bind (pow_two j (by omega)); rintro u ⟨hu,ru,eu⟩
  take_ok (from_int u hu ru n) with p hp
  apply spec_bind (divide_spec p 3#u64 (by decide)); rintro a ⟨la,ea⟩
  apply spec_bind (empty n); rintro z ⟨lz,ez⟩
  apply log_loop run hr _ _ (by scalar_tac) (by omega) a z (by omega) (la.trans (hp.1.trans lz.symm)) _ ez
  rw [ea,hp.2,eu,Int.natAbs_pow,hj,hk]; rfl

/-- On a cache hit the mutex supplies a previously computed value at a scale
    at least as large. Truncation (including a zero shift) adds at most one unit. -/
theorem cache_hit {w : Nat} (k : U64) {z : Integer} (h : LogApprox (w+k.val) 2 z)
    (fit : w+k.val ≤ limit) : fixed.shift_right z k ⦃ LogApprox w 3 ⦄ := by
  have := space
  have rz := has_room (Nat.lt_of_le_of_lt (bits_le h.good (h.size (by norm_num))) (by omega))
  apply spec_mono (drop_guard h rz k rfl); intro v hv
  exact ⟨hv.good,hv.pos,hv.close.trans (by linarith [div_le_self (by norm_num : (0:ℝ) ≤ 2) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k.val))])⟩
end Verin.Verified.Exp
