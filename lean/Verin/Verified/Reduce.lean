module
public import Verin.Verified.Cancellation
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer rational
namespace Verin.Verified

theorem common_factor (a b : Integer) (ha : valid a) (hb : valid b) (bp : 0 < value b)
    (ca : workspace (limbs a)) (cb : workspace (limbs b))
    (run : verin_execution.run.Run) (hr : ready (some run)) :
    gcd.Integer.gcd a b run ⦃ out => ∃ g, out = .Ok g ∧ valid g ∧ value g = Int.gcd (value a) (value b) ∧
      0 < value g ∧ value g ∣ value a ∧ value g ∣ value b ∧ limbs g ≤ limbs b ⦄ := by
  apply spec_mono (gcd_spec a b ha hb ca cb run hr)
  rintro _ ⟨g,rfl,hg,eg⟩
  have p := Int.gcd_pos_of_ne_zero_right (value a) bp.ne'
  have le := Nat.gcd_le_right (value a).natAbs (show 0 < (value b).natAbs by omega)
  rw [← Int.gcd_eq_natAbs_gcd_natAbs] at le
  exact ⟨g,rfl,hg,eg,by omega,by rw [eg]; exact Int.gcd_dvd_left _ _,
    by rw [eg]; exact Int.gcd_dvd_right _ _,limbs_mono hg (by omega)⟩

theorem orient (a b : Integer) (ha : valid a) (hb : valid b) (nz : value b ≠ 0) :
    (if decide (value b < 0) then do
      let u ← Integer.negate a
      let v ← Integer.negate b
      ok (u,v)
    else ok (a,b)) ⦃ p => valid p.1 ∧ valid p.2 ∧ 0 < value p.2 ∧
      limbs p.1 ≤ limbs a ∧ limbs p.2 ≤ limbs b ∧
      (value p.1 : ℚ)/value p.2 = (value a : ℚ)/value b ⦄ := by
  simp only [decide_eq_true_eq]
  split
  · apply spec_bind (negate_spec a ha)
    rintro u ⟨hu,eu⟩
    apply spec_bind (negate_spec b hb)
    rintro v ⟨hv,ev⟩
    simp only [spec_ok]
    exact ⟨hu,hv,by simp [ev]; omega,limbs_mono hu (by rw [eu,Int.natAbs_neg]),
      limbs_mono hv (by rw [ev,Int.natAbs_neg]),by simp [eu,ev]⟩
  · simp [ha,hb]; omega

theorem reduce_spec (a b : Integer) (ha : valid a) (hb : valid b) (nz : value b ≠ 0)
    (ca : workspace (limbs a)) (cb : workspace (limbs b))
    (run : verin_execution.run.Run) (hr : ready (some run)) :
    rational.reduce a b run ⦃ ratResult ((value a : ℚ)/value b) ⦄ := by
  unfold rational.reduce
  rw [negative_eq b hb]
  simp [-decide_eq_true_eq]
  apply spec_bind (orient a b ha hb nz)
  rintro ⟨u,v⟩ ⟨hu,hv,vp,lu,lv,e⟩
  simp only at hu hv vp lu lv e
  apply spec_bind (common_factor u v hu hv vp (ca.down lu) (cb.down lv) run hr)
  rintro _ ⟨g,rfl,hg,eg,gp,du,dv,lg⟩
  simp [core.result.Result.Insts.CoreOpsTry.branch,Integer.ONE,Integer.small,one_eq _ hg]
  rw [← e]
  split
  · rename_i one
    have cop : IsCoprime (value u) (value v) := Int.isCoprime_iff_gcd_eq_one.mpr (by omega)
    simp only [spec_ok]; exact ⟨_,rfl,⟨hu,hv,vp,cop⟩,rfl⟩
  · have := ca.1; have := cb.1
    apply spec_bind (divide_exact_spec u g hu hg gp.ne' du (by omega) (by omega) run hr)
    rintro _ ⟨i,rfl,hi,ei,_⟩
    simp
    apply spec_bind (divide_exact_spec v g hv hg gp.ne' dv (by omega) (by omega) run hr)
    rintro _ ⟨j,rfl,hj,ej,_⟩
    simp
    exact ⟨_,rfl,⟨hi,hj,cofactor_pos vp gp ej,cancelled gp eg ei ej⟩,fraction_cancel gp ei ej⟩

@[step] theorem rational_new_spec (a b : Integer) (ha : valid a) (hb : valid b) (nz : value b ≠ 0)
    (ca : workspace (limbs a)) (cb : workspace (limbs b))
    (run : verin_execution.run.Run) (hr : ready (some run)) :
    Rational.new a b run ⦃ ratResult ((value a : ℚ)/value b) ⦄ := by
  simp [Rational.new,zero_eq _ hb,nz]
  apply spec_bind (reduce_spec a b ha hb nz ca cb run hr)
  rintro _ ⟨z,rfl,hz⟩
  simp [core.result.Result.Insts.CoreOpsTry.branch,ratResult,hz]

@[step] theorem rational_new_zero (a b : Integer) (hb : valid b) (zero : value b = 0)
    (run : verin_execution.run.Run) : Rational.new a b run ⦃ r => r = .Err .DivisionByZero ⦄ := by
  simp [Rational.new,zero_eq _ hb,zero]

example (run : verin_execution.run.Run) (hr : ready (some run)) :
    Rational.new ⟨.Small 4#i64⟩ ⟨.Small (-8)#i64⟩ run ⦃ ratResult (4/(-8)) ⦄ := by
  simpa [value] using rational_new_spec ⟨.Small 4#i64⟩ ⟨.Small (-8)#i64⟩ trivial trivial
    (by simp [value]) (by simp [workspace,limbs]; scalar_tac) (by simp [workspace,limbs]; scalar_tac) run hr

example (run : verin_execution.run.Run) : Rational.new big ⟨.Small 0#i64⟩ run
    ⦃ r => r = .Err .DivisionByZero ⦄ := rational_new_zero big ⟨.Small 0#i64⟩ trivial (by simp [value]) run

end Verin.Verified
