module
public import Cedar.Verified.Exp.Examples
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Interval
open Enclosure Exp Real

open intervals
abbrev FitsD (a : D) := Band (-4194304) 4194304 a
abbrev FitsB (x : ℝ) (a : B) := Window (-4194304) 4194304 x a

theorem within_spec {a} (ha : Bounded a) (s : I64) (ps : 0 < s.val) (ls : s.val ≤ 4194304) :
    within a s ⦃ success (fun _ => Band (-s.val) s.val a) ⦄ := by
  have := limit_eq
  simp only [intervals.within,dyadic.Dyadic.impl.exponent,dyadic.Dyadic.impl.mantissa,bind_ok]
  step as ⟨i,hi⟩; split
  · simp
  split
  · simp
  apply spec_bind (length _ ha.mant ha.cap); intro n hn; have sn := hn.le ha.fit
  apply spec_bind (UScalar.hcast_inBounds_spec .I64 n (by scalar_tac)); intro j hj
  step as ⟨k,hk⟩; split
  · simp
  simp only [spec_ok,success_ok]
  exact ⟨ha.toCanonical,on_grid (by scalar_tac),(real_upper hn.1).trans_le (unit_mono.mpr (by scalar_tac))⟩

theorem check_spec {a x} (ha : Holds x a) : intervals.check a ⦃ success (fun _ => FitsB x a) ⦄ := by
  simp only [intervals.check,ball.Ball.impl.midpoint,ball.Ball.impl.radius,bind_ok]
  take_ok (within_spec ha.mid 4194304#i64 (by decide) (by decide)) with uu hm
  apply spec_mono (within_spec ha.rad.bd 4194304#i64 (by decide) (by decide)); intro r t u e
  exact ⟨ha,hm,t u e⟩

theorem safe {x a} (h : FitsB x a) : endpointBudget a := by
  by_cases p : real a.midpoint = 0
  · exact .inr (.inr p)
  by_cases q : real a.radius = 0
  · exact .inr (.inl q)
  have m := h.centre.range p; have r := h.spread.range q
  left; simp only [close,widen_exp,limit_eq]; omega

theorem root_spec {a x} (h : Holds x a) (p : U64) (hp : p.val ≤ limit) (run : Exec) (hr : ready (some run)) :
    root a p run ⦃ success (Holds (√x)) ⦄ := by
  unfold root; take_ok (check_spec h) with uu hw
  apply spec_bind (sqrt_ball h (safe hw) p hp run hr); intro r t
  cases r with
  | Ok v => exact (spec_ok _).mpr (success_ok.mpr (t v rfl).2)
  | Err e => cases e <;> simp

theorem hull_spec {a b x y z} (ha : Holds x a) (hb : Holds y b) (lo : x ≤ z) (hi : z ≤ y) :
    intervals.hull a b ⦃ success (Holds z) ⦄ := by
  unfold intervals.hull; take_ok (check_spec ha) with uu l; take_ok (check_spec hb) with vv r
  exact Exp.hull l r (by rw [limit_eq]; decide) lo hi

theorem abs_band {l h a} (ha : Band l h a) (cap : h-l ≤ limit) :
    dyadic.Dyadic.abs a ⦃ b => Band l h b ∧ real b = |real a| ⦄ := by
  apply spec_mono (magnitude_abs _ (ha.bd cap)); rintro b ⟨hb,e⟩
  obtain ⟨z,hz⟩ := ha.grid
  exact ⟨⟨hb.toCanonical,⟨|z|,by rw [e,hz,abs_mul,abs_of_pos (unit_pos _),Int.cast_abs]⟩,by rw [e,abs_abs]; exact ha.high⟩,e⟩

theorem top_spec {l h a} (ha : Band l h a) (lo : -8388608 ≤ l) (hi : h ≤ 8388608) :
    balls.top a ⦃ i => real a ≠ 0 → l ≤ i.val ∧ i.val ≤ h ∧ |real a| < unit i.val ⦄ := by
  have := limit_eq; have b := ha.bd (by omega)
  simp only [balls.top,Enclosure.is_zero b,bind_ok,decide_eq_true_eq,dyadic.Dyadic.impl.exponent,dyadic.Dyadic.impl.mantissa]
  split
  · step as ⟨i,hi⟩; step as ⟨j,hj⟩; simp_all
  rename_i nz; have r := ha.range nz
  apply spec_bind (length _ b.mant b.cap); intro n hn; have sn := hn.le b.fit
  apply spec_bind (UScalar.hcast_inBounds_spec .I64 n (by scalar_tac)); intro j hj
  step as ⟨k,hk⟩
  have e : Top a k.val := ⟨n.val,by omega,hn⟩
  have t := e.lower (mt (real_zero a).mpr nz)
  have u : unit k.val < unit (h+1) := by rw [unit_add,show unit 1 = 2 by simp [unit]]; linarith [ha.high]
  have := unit_mono.mp u.le
  have lt : k.val < h+1 := _root_.lt_of_le_of_ne this (by intro e; rw [e] at u; exact lt_irrefl _ u)
  exact ⟨by omega,by omega,e.upper⟩
end Cedar.Verified.Interval
