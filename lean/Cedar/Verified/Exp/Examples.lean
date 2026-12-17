module
public import Cedar.Verified.Exp.Inclusion
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Exp
open Enclosure

/-- Instantiate the cache contract with the actual extracted series, without
    retaining results. No numerical assumptions on tuning or reduction. -/
theorem fresh {run} (hr : ready (some run)) {plan suggest}
    (tuning : ∀ m p, plan m p ⦃ success (fun _ => True) ⦄)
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

theorem positive_input : InputBall 1 ⟨one,zero⟩ := by
  refine ⟨⟨⟨one_bd,radius_zero,by simp [contains]⟩,single_band,zero_good,⟨0,by simp⟩,?_⟩,by simp⟩
  simpa using unit_pos 1048576

theorem wide_input (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 2) : InputBall x ⟨one,one⟩ :=
  ⟨⟨unit_interval x hx,single_band,single_band⟩,by norm_num⟩

theorem exact_origin (cache plan suggest) (run : Exec) (p : U64) :
    exponential.exponential cache plan suggest ⟨zero,zero⟩ p run = ok (.Ok ⟨one,zero⟩) ∧
      Holds (Real.exp 0) ⟨one,zero⟩ := by
  refine ⟨?_,by rw [Real.exp_zero]; exact positive_input.toHolds⟩
  simp [exponential.exponential,exponential.exact_zero,ball.Ball.is_exact,Enclosure.is_zero zero_bound,ball.Ball.impl.midpoint,balls.one,balls.exact,ball.Ball.from_dyadic]
end Cedar.Verified.Exp
