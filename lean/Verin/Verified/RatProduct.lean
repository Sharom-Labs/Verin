module
public import Verin.Verified.Reduce
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer rational
namespace Verin.Verified

theorem zero_result {E : Type} : ratResult (E := E) 0 (.Ok ⟨⟨.Small 0#i64⟩,⟨.Small 1#i64⟩⟩) :=
  ⟨_,rfl,zero_normal⟩

set_option maxHeartbeats 1000000 in
@[step] theorem rational_multiply_spec (x y : Rational) (hx : Normal x) (hy : Normal y)
    (cap : workspace (width x + width y)) (run : verin_execution.run.Run) (hr : ready (some run)) :
    Rational.multiply x y run ⦃ ratResult (ratValue x * ratValue y) ⦄ := by
  have size := cap.1
  unfold width at size cap
  simp [Rational.multiply,Rational.is_zero,zero_eq _ hx.num,zero_eq _ hy.num,
    is_integer_eq x hx,is_integer_eq y hy,rat_zero,core.result.Result.Insts.CoreOpsTry.branch]
  split
  · rename_i eq; rw [hx.zero_iff.mpr eq,zero_mul]; simp only [spec_ok]; exact zero_result
  split
  · rename_i eq; rw [hy.zero_iff.mpr eq,mul_zero]; simp only [spec_ok]; exact zero_result
  rw [← ite_and]
  split
  · rename_i both; obtain ⟨dx,dy⟩ := both
    apply spec_bind (multiply_spec _ _ hx.num hy.num run hr (by omega))
    rintro _ ⟨n,rfl,hn,en⟩
    simp [Rational.from_integer,Integer.ONE,Integer.small]
    refine ⟨_,rfl,?_⟩
    have e : ratValue x * ratValue y = value n := by simp [ratValue,dx,dy,en]
    rw [e]; exact from_integer_normal n hn
  apply spec_bind (common_factor _ _ hx.num hy.den hy.pos (cap.down (by omega)) (cap.down (by omega)) run hr)
  rintro _ ⟨g,rfl,hg,eg,gp,da,dd,lg⟩
  simp
  apply spec_bind (common_factor _ _ hy.num hx.den hx.pos (cap.down (by omega)) (cap.down (by omega)) run hr)
  rintro _ ⟨h,rfl,hh,eh,hp,dc,db,lh⟩
  simp
  apply spec_bind (divide_exact_spec _ _ hx.num hg gp.ne' da (by omega) (by omega) run hr)
  rintro _ ⟨i,rfl,hi,ei,li⟩
  simp
  apply spec_bind (divide_exact_spec _ _ hy.num hh hp.ne' dc (by omega) (by omega) run hr)
  rintro _ ⟨j,rfl,hj,ej,lj⟩
  simp
  apply spec_bind (multiply_spec _ _ hi hj run hr (by omega))
  rintro _ ⟨n,rfl,hn,en⟩
  simp
  apply spec_bind (divide_exact_spec _ _ hx.den hh hp.ne' db (by omega) (by omega) run hr)
  rintro _ ⟨k,rfl,hk,ek,lk⟩
  simp
  apply spec_bind (divide_exact_spec _ _ hy.den hg gp.ne' dd (by omega) (by omega) run hr)
  rintro _ ⟨l,rfl,hl,el,ll⟩
  simp
  apply spec_bind (multiply_spec _ _ hk hl run hr (by omega))
  rintro _ ⟨d,rfl,hd,ed⟩
  simp
  obtain ⟨p,c,e⟩ := cross_cancel hx.cop hy.cop hx.pos hy.pos gp hp eg eh ei ej ek el
  refine ⟨_,rfl,⟨hn,hd,?_,?_⟩,?_⟩
  · change 0 < value d; rwa [ed]
  · rw [en,ed]; exact c
  · unfold ratValue; rw [en,ed]; exact e

@[step] theorem rational_divide_spec (x y : Rational) (hx : Normal x) (hy : Normal y) (nz : ratValue y ≠ 0)
    (cap : workspace (width x + width y)) (run : verin_execution.run.Run) (hr : ready (some run)) :
    Rational.divide x y run ⦃ ratResult (ratValue x / ratValue y) ⦄ := by
  unfold Rational.divide
  apply spec_bind (reciprocal_spec y hy nz)
  rintro _ ⟨z,rfl,⟨hz,ez⟩,sz⟩
  simp [core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (rational_multiply_spec x z hx hz (cap.down (by omega)) run hr)
  rintro _ ⟨u,rfl,rep⟩
  rw [ez,← div_eq_mul_inv] at rep
  simp [ratResult,rep]

@[step] theorem rational_divide_zero (x y : Rational) (hy : Normal y) (zero : ratValue y = 0)
    (run : verin_execution.run.Run) : Rational.divide x y run ⦃ out => out = .Err .DivisionByZero ⦄ := by
  unfold Rational.divide
  apply spec_bind (reciprocal_zero y hy zero)
  rintro _ rfl
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem half_room : workspace (width half + width half + 1) := by
  simp [workspace,width,limbs,half]; scalar_tac

example (run : verin_execution.run.Run) (hr : ready (some run)) :
    Rational.multiply half half run ⦃ ratResult (1/4) ⦄ := by
  have h := rational_multiply_spec _ _ half_normal half_normal (half_room.down (by omega)) run hr
  norm_num [half_value] at h ⊢; exact h

example (run : verin_execution.run.Run) (hr : ready (some run)) :
    Rational.divide half half run ⦃ ratResult 1 ⦄ := by
  have h := rational_divide_spec _ _ half_normal half_normal (by rw [half_value]; norm_num)
    (half_room.down (by omega)) run hr
  norm_num [half_value] at h; exact h

example (run : verin_execution.run.Run) :
    Rational.divide half ⟨⟨.Small 0#i64⟩,⟨.Small 1#i64⟩⟩ run ⦃ out => out = .Err .DivisionByZero ⦄ :=
  rational_divide_zero _ _ zero_normal.1 zero_normal.2 run

end Verin.Verified
