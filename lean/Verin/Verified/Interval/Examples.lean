module
public import Verin.Verified.Interval.Rotation
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Interval
open Enclosure Exp Real

/-- Successful extracted runs; no assumptions on the cache or precision planner. -/
theorem tiny_origin (p : U64) (run : Exec) :
    near_zero.odd_near_zero ⟨zero,zero⟩ p run = ok (.Ok (some ⟨zero,zero⟩)) := by
  have m : intervals.magnitude ⟨zero,zero⟩ = ok (.Ok zero) := by
    simp [intervals.magnitude,ball.Ball.impl.midpoint,ball.Ball.impl.radius,dyadic.Dyadic.abs,
      Integer.abs,negative_eq _ zero_bound.mant,integer_clone,dyadic.Dyadic.add,
      dyadic.Dyadic.is_far_from,dyadic.Dyadic.is_zero,dyadic.scaled.Scaled.add,
      dyadic.scaled.Scaled.into_dyadic,dyadic.Dyadic.normalize,widen,zero_eq _ zero_bound.mant,value]
  simp [near_zero.odd_near_zero,m,core.result.Result.Insts.CoreOpsTry.branch,Enclosure.is_zero zero_bound,
    balls.zero,balls.exact,ball.Ball.from_dyadic]

theorem odd_origin (c t s k e u) (p : U64) (run : Exec) :
    hyperbolic.sinh_real c t s ⟨zero,zero⟩ p run = ok (.Ok ⟨zero,zero⟩) ∧
    hyperbolic.tanh_real c t s ⟨zero,zero⟩ p run = ok (.Ok ⟨zero,zero⟩) ∧
    inverse_trigonometric.arcsin_real k e u ⟨zero,zero⟩ p run = ok (.Ok ⟨zero,zero⟩) ∧
    Holds (sinh 0) ⟨zero,zero⟩ ∧ Holds (tanh 0) ⟨zero,zero⟩ ∧ Holds (arcsin 0) ⟨zero,zero⟩ := by
  simp [hyperbolic.sinh_real,hyperbolic.tanh_real,inverse_trigonometric.arcsin_real,tiny_origin,
    core.result.Result.Insts.CoreOpsTry.branch,origin_input.toHolds]
end Verin.Verified.Interval
