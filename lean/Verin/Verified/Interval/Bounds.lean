module
public import Verin.Verified.Interval.Compare
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Interval
open Enclosure Exp Real

open intervals

theorem stepSize {l h a} (ha : Band l h a) (lo : -8388608 ≤ l) (hi : h ≤ 8388608)
    (p : U64) (hp : p.val ≤ limit) : balls.relative_bits a p ⦃ b => b.val ≤ 2*p.val+64 ⦄ := by
  have := limit_eq; have b := ha.bd (by omega)
  unfold balls.relative_bits; apply spec_bind (top_spec ha lo hi); intro s hs
  simp only [Enclosure.is_zero b,bind_ok,decide_eq_true_eq]; split
  · simp
  rename_i nz; obtain ⟨ll,_,_⟩ := hs nz; split
  · simp
  step as ⟨i,ei⟩; step as ⟨c,ec⟩; step as ⟨j,ej⟩
  apply spec_bind (IScalar.hcast_inBounds_spec .U64 j (by scalar_tac)); intro d ed
  split <;> rw [spec_ok] <;> scalar_tac

theorem lower_spec {a x l h} (ha : Window l h x a) (cap : h-l ≤ limit) : lower a
    ⦃ success (fun d => Band l (h+1) d ∧ real d = real a.midpoint-real a.radius) ⦄ := by
  simp only [lower,ball.Ball.impl.midpoint,ball.Ball.impl.radius,bind_ok]; exact band_sub ha.centre ha.spread cap

theorem upper_spec {a x l h} (ha : Window l h x a) (cap : h-l ≤ limit) : upper a
    ⦃ success (fun d => Band l (h+1) d ∧ real d = real a.midpoint+real a.radius) ⦄ := by
  simp only [upper,ball.Ball.impl.midpoint,ball.Ball.impl.radius,bind_ok]; exact band_add ha.centre ha.spread cap

theorem magnitude_spec {a x l h} (ha : Window l h x a) (cap : h-l ≤ limit) : intervals.magnitude a
    ⦃ success (fun d => Band l (h+1) d ∧ real d = |real a.midpoint| + real a.radius) ⦄ := by
  simp only [intervals.magnitude,ball.Ball.impl.midpoint,ball.Ball.impl.radius,bind_ok]
  apply spec_bind (abs_band ha.centre cap); rintro d ⟨hd,e⟩; rw [← e]; exact band_add hd ha.spread cap

theorem pos {a x} (ha : FitsB x a) : positive a ⦃ success (fun b => b = true ↔ 0 < real a.midpoint-real a.radius) ⦄ := by
  have := limit_eq
  unfold positive; take_ok (lower_spec ha (by omega)) with d hd
  apply spec_bind (sign (hd.1.bd (by omega))); intro i hi; rw [← hd.2]; rcases hi with ⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩ <;> simp [h,_root_.not_lt.mpr h.le]

theorem neg {a x} (ha : FitsB x a) : intervals.negative a ⦃ success (fun b => b = true ↔ real a.midpoint+real a.radius < 0) ⦄ := by
  have := limit_eq
  unfold intervals.negative; take_ok (upper_spec ha (by omega)) with d hd
  apply spec_bind (sign (hd.1.bd (by omega))); intro i hi; rw [← hd.2]; rcases hi with ⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩ <;> simp [h,_root_.not_lt.mpr h.le]

theorem nonneg {a x} (ha : FitsB x a) : nonnegative a ⦃ success (fun b => b = true ↔ 0 ≤ real a.midpoint-real a.radius) ⦄ := by
  have := limit_eq
  unfold nonnegative; take_ok (lower_spec ha (by omega)) with d hd
  apply spec_bind (sign (hd.1.bd (by omega))); intro i hi; rw [← hd.2]; rcases hi with ⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩ <;> simp [h]; linarith

theorem clamp {a x} (ha : Holds x a) (px : 0 ≤ x) : clamp_nonnegative a ⦃ success (Holds x) ⦄ := by
  have := limit_eq
  unfold clamp_nonnegative; take_ok (check_spec ha) with u hu
  take_ok (nonneg hu) with b _hb; split
  · simp [ha]
  take_ok (upper_spec hu (by omega)) with high hh
  have bh := hh.1.bd (by omega)
  simp only [dyadic.Dyadic.is_negative,negative_eq _ bh.mant,bind_ok]; split
  · simp
  take_ok (shift_dyadic _ bh (-1)#i64) with half hd
  simp only [clone_eq,bind_ok]; apply new_ball _ _ hd.1 hd.1
  rw [hd.2.1,hh.2,show unit ((-1)#i64:I64).val = 2⁻¹ by change unit (-1) = _; simp [unit],abs_le]
  constructor <;> linarith [(interval _ _ |>.mp ha.mem).2]
end Verin.Verified.Interval
