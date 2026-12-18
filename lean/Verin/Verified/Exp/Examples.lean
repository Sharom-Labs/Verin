module
public import Verin.Verified.Exp.Inclusion
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Exp
open Enclosure

/-- Instantiate the cache contract with the actual extracted series, without
    retaining results. No numerical assumptions on tuning or reduction. -/
theorem fresh {run} (hr : ready (some run)) {plan suggest}
    (tuning : ∀ (i : I64) (p : U64), i.val ≤ 62 → p.val ≤ 1048576 → plan i p ⦃ _ => True ⦄)
    (proposal : ∀ m i a b, suggest m i a b run ⦃ success (fun _ => True) ⦄)
    {x a} (h : InputBall x a) (p : U64) :
    exponential.exponential constants.compute_logarithm_of_two plan suggest a p run
      ⦃ success (Holds (Real.exp x)) ⦄ := by
  apply inclusion ⟨?_,tuning,proposal⟩ hr h
  intro w hw
  apply spec_mono (compute_log_two w (by rw [limit_eq]; omega) run hr)
  intro r t v e; have hv := t v e
  exact ⟨hv.good,hv.pos,hv.close.trans (by norm_num)⟩

theorem single_band : Band (-1048576) 1048576 one := by
  refine ⟨one_bd.toCanonical,on_grid (by scalar_tac),?_⟩
  rw [one_val,abs_one]; exact (show (1:ℝ) < unit 1 by norm_num [unit]).trans_le (unit_mono.mpr (by decide))

theorem zero_band : Band (-1048576) 1048576 zero := by
  refine ⟨zero_good,⟨0,by simp⟩,?_⟩
  simpa using unit_pos 1048576

theorem origin_input : InputBall 0 ⟨zero,zero⟩ :=
  ⟨⟨⟨zero_bound,radius_zero,by simp [contains]⟩,zero_band,zero_band⟩,by simp⟩

theorem positive_input : InputBall 1 ⟨one,zero⟩ :=
  ⟨⟨⟨one_bd,radius_zero,by simp [contains]⟩,single_band,zero_band⟩,by simp⟩

/-- The closed interval [1/2, 3/2] exercises the inclusive narrow threshold. -/
theorem narrow_input (x : ℝ) (hx : x ∈ Set.Icc (1/2:ℝ) (3/2)) :
    InputBall x ⟨one,⟨⟨.Small 1#i64⟩,(-1)#i64⟩⟩ := by
  let d : D := ⟨⟨.Small 1#i64⟩,(-1)#i64⟩
  have eq : real d = 1/2 := by norm_num [real,d,value,unit]
  have c : Canonical d := ⟨trivial,.inr rfl⟩
  have r : Radius d := ⟨c,by change 1 < 2^30; decide,by rw [eq]; norm_num⟩
  have b : Band (-1048576) 1048576 d := by
    refine ⟨c,on_grid (by simp [d]),?_⟩
    rw [eq]; apply _root_.lt_of_lt_of_le _ (unit_mono.mpr (by decide : (0:ℤ) ≤ 1048576)); norm_num [unit]
  change InputBall x ⟨one,d⟩
  refine ⟨⟨⟨one_bd,r,?_⟩,single_band,b⟩,by simp [eq]; norm_num⟩
  rw [interval]; norm_num [eq]; exact hx

theorem wide_input (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 2) : InputBall x ⟨one,one⟩ :=
  ⟨⟨unit_interval x hx,single_band,single_band⟩,by norm_num⟩

theorem exact_origin (cache plan suggest) (run : Exec) (p : U64) :
    exponential.exponential cache plan suggest ⟨zero,zero⟩ p run = ok (.Ok ⟨one,zero⟩) ∧
      Holds (Real.exp 0) ⟨one,zero⟩ := by
  refine ⟨?_,by rw [Real.exp_zero]; exact positive_input.toHolds⟩
  simp [exponential.exponential,exponential.exact_zero,ball.Ball.is_exact,
    Enclosure.is_zero zero_bound,ball.Ball.impl.midpoint,balls.one,balls.exact,ball.Ball.from_dyadic]
end Verin.Verified.Exp
