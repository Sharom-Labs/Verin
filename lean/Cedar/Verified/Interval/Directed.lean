module
public import Cedar.Verified.Interval.Bounds
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Interval
open Enclosure Exp Real

open intervals

theorem small : BOUND_BITS.val ≤ limit := by rw [limit_eq,BOUND_BITS]; decide

theorem prodUp {a b} (ha : Bounded a) (hb : Bounded b) {run} (hr : ready (some run)) :
    product_up a b run ⦃ success (fun d => Bounded d ∧ real a * real b ≤ real d) ⦄ := by
  unfold product_up
  take_ok (product_round _ _ ha hb BOUND_BITS .TowardPositiveInfinity run hr) with z hz
  have h := hz.bounded small; have g := hz.upper h.cap; cases z; simp; exact ⟨h,g⟩

theorem prodDown {a b} (ha : Bounded a) (hb : Bounded b) {run} (hr : ready (some run)) :
    product_down a b run ⦃ success (fun d => Bounded d ∧ real d ≤ real a * real b ∧ (0 < real a * real b → 0 < real d)) ⦄ := by
  unfold product_down
  take_ok (product_round _ _ ha hb BOUND_BITS .TowardNegativeInfinity run hr) with z hz
  have h := hz.bounded small; have g := hz.lower h.cap; cases z; simp; exact ⟨h,g,hz.sign.1⟩

theorem sumDown {a b} (ha : Bounded a) (hb : Bounded b) :
    sum_down a b ⦃ success (fun d => Bounded d ∧ real d ≤ real a + real b) ⦄ := by
  unfold sum_down
  take_ok (add_round _ _ ha hb BOUND_BITS small .TowardNegativeInfinity) with z hz
  have h := hz.bounded small; have g := hz.lower h.cap; cases z; simp; exact ⟨h,g⟩

theorem rootDown {a} (ha : Bounded a) {run} (hr : ready (some run)) :
    root_down a run ⦃ success (fun d => Bounded d ∧ real d ≤ √(real a)) ⦄ := by
  unfold root_down
  take_ok (root_round _ ha BOUND_BITS small .TowardNegativeInfinity run hr) with z hz
  have h := hz.bounded small; have g := hz.lower h.cap; cases z; simp; exact ⟨h,g⟩

theorem divUp {a b} (ha : Bounded a) (hb : Bounded b) {run} (hr : ready (some run)) :
    quotient_up a b run ⦃ success (fun d => Bounded d ∧ 0 < real b ∧ real a / real b ≤ real d) ⦄ := by
  unfold quotient_up; apply spec_bind (sign hb); intro i hi; split
  · simp
  have pos : 0 < real b := by rcases hi with ⟨_,rfl⟩|⟨_,rfl⟩|⟨h,_⟩ <;> first | exact h | scalar_tac
  take_ok (div_round _ _ ha hb BOUND_BITS small .TowardPositiveInfinity run hr) with z hz
  have h := hz.bounded small; have g := hz.upper h.cap; cases z; simp; exact ⟨h,pos,g⟩

theorem grow_spec {a x y w} (ha : Holds x a) (hw : Bounded w) (le : |y-x| ≤ real w) :
    grow a w ⦃ success (Holds y) ⦄ := by
  simp only [grow,ball.Ball.impl.radius,ball.Ball.impl.midpoint,bind_ok,clone_eq]
  take_ok (within_spec ha.rad.bd 4194304#i64 (by decide) (by decide)) with u hu
  take_ok (within_spec hw 4194304#i64 (by decide) (by decide)) with v hv
  have := limit_eq
  take_ok (band_add hu hv (by scalar_tac)) with d hd
  apply new_ball _ _ ha.mid (hd.1.bd (by scalar_tac)); rw [hd.2,abs_le]
  constructor <;> linarith [abs_le.mp ha.mem,abs_le.mp le]

theorem spread_spec {a x y r s run} (ha : Holds x a) (hr : Bounded r) (hs : Bounded s)
    (env : ready (some run)) (le : |y-x| ≤ real r * real s) : spread a r s run ⦃ success (Holds y) ⦄ := by
  simp only [spread,Enclosure.is_zero hr,bind_ok,decide_eq_true_eq]; split
  · rename_i e; rw [e,zero_mul,abs_nonpos_iff,sub_eq_zero] at le; simp [le,ha]
  take_ok (prodUp hr hs env) with d hd; exact grow_spec ha hd.1 (le.trans hd.2)

theorem spreadOver {a x y r s run} (ha : Holds x a) (hr : Bounded r) (hs : Bounded s)
    (env : ready (some run)) (z : real r = 0 → y = x) (le : 0 < real s → |y-x| ≤ real r / real s) :
    spread_over a r s run ⦃ success (Holds y) ⦄ := by
  simp only [spread_over,Enclosure.is_zero hr,bind_ok,decide_eq_true_eq]; split
  · simp [z (by assumption),ha]
  take_ok (divUp hr hs env) with d hd; exact grow_spec ha hd.1 ((le hd.2.1).trans hd.2.2)
end Cedar.Verified.Interval
