module
public import Cedar.Verified.Box.Angle
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Box
open Enclosure Exp Real

/-- Explicit interface of the unverified real inverse tangent kernel. -/
def Atan (f : atanType) (p : U64) (run : Exec) := ∀ {x a}, Holds x a →
  f a p run ⦃ success (Holds (arctan x)) ⦄

theorem compareZero {x a} (h : Holds x a) (ha : Regular a) :
    ball.Ball.compare a ⟨zero,zero⟩ ⦃ o => ∀ c, o = some c → Relative x 0 c ⦄ := by
  apply compare_ball h origin_input.toHolds ha
  simp [Regular,exponentFit,limit_eq]

theorem endpoint {x b} (h : Holds x b) (hb : Regular b) :
    ball.Ball.enclosure b ⦃ pair => rational.Rational.signum pair.1
    ⦃ i => i ≥ 0#i32 → 0 ≤ x ⦄ ⦄ := by
  apply spec_mono (Enclosure.enclosure h hb); rintro ⟨l,u⟩ ⟨hl,_,e,_⟩
  apply spec_mono (signum_spec _ hl.num); intro i hi hi'
  have n : 0 ≤ value l.numerator := by
    by_contra! neg; rw [Int.sign_eq_neg_one_of_neg neg] at hi; scalar_tac
  have d := hl.pos
  have q : 0 ≤ (ratValue l:ℝ) := by unfold ratValue; positivity
  change (ratValue l:ℝ) = _ at e; rw [e] at q
  linarith [(abs_le.mp h.mem).1]

set_option maxHeartbeats 1800000 in
theorem argument {k u v run f} (tr : Trig.Environment k u v run) (hr : ready (some run))
    {z : ℂ} {a b} (ha : Holds z.re a) (hb : Holds z.im b) (ra : Regular a) (rb : Regular b)
    (p : U64) (hp : p.val + 24 ≤ 1048576) (atn : Atan f p run) :
    complex.argument k f a b p run ⦃ success (Holds z.arg) ⦄ := by
  have lp : p.val ≤ limit := by rw [limit_eq]; omega
  simp only [complex.argument,balls.zero,zero_def,balls.exact,ball.Ball.from_dyadic,bind_ok]
  apply spec_bind (compareZero ha ra); intro r er
  rcases r with _|(_|_|_) <;> simp only [bind_ok]
  case some.gt =>
    rw [right (er .gt rfl)]
    take_ok (div_ball hb ha p lp run hr) with d hd; exact atn hd.2
  all_goals
    apply spec_bind (compareZero hb rb); intro i ei
    rcases i with _|(_|_|_) <;> simp only [bind_ok,ite_true,Bool.false_eq_true,ite_false]
  all_goals first
    | solve | simp
    | (rw [upper (ei .gt rfl)]
       take_ok (div_ball ha hb p lp run hr) with d hd
       take_ok (atn hd.2) with t ht
       take_ok (semicircle tr p hp) with q hq
       exact sub_ball hq ht p lp)
    | (rw [lower (ei .lt rfl)]
       take_ok (div_ball ha hb p lp run hr) with d hd
       take_ok (atn hd.2) with t ht
       take_ok (semicircle tr p hp) with q hq
       apply spec_bind (negative_ball hq); intro y hy; exact sub_ball hy ht p lp)
    | (apply spec_bind (endpoint hb rb); rintro ⟨l,u⟩ hl
       apply spec_bind hl; intro j hj; split
       · rename_i e; rw [cut (er .lt rfl) (hj e)]
         take_ok (div_ball hb ha p lp run hr) with d hd
         take_ok (atn hd.2) with t ht
         take_ok (circle tr p hp) with q hq
         exact add_ball hq ht p lp
       · simp)
end Cedar.Verified.Box
