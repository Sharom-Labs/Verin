module
public import Cedar.Verified.Interval.Radial
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Interval
open Enclosure Exp Real

open square_root

theorem absMember {x a} (h : Holds x a) : |x| ≤ |real a.midpoint|+real a.radius := by
  have e := h.mem; unfold contains at e; linarith [abs_sub_abs_le_abs_sub x (real a.midpoint)]

theorem realRoot {x a run} (ha : FitsB x a) (p : U64) (hp : p.val ≤ limit) (hr : ready (some run)) :
    real_square_root a p run ⦃ success (box (rootC x)) ⦄ := by
  have := limit_eq; unfold real_square_root; take_ok (nonneg ha) with b hb; split
  · have pos := (hb.mp (by assumption)).trans ((interval _ _).mp ha.mem).1
    have eq : rootC x = (√x:ℂ) := by
      apply Complex.ext
      · rw [rootRe]; simp [abs_of_nonneg pos]
      · rw [rootIm (by simp)]; simp [abs_of_nonneg pos]
    rw [eq]; take_ok (root_spec ha.toHolds p hp run hr) with y hy
    apply spec_bind (Box.liftReal hy); intro z hz; simp [hz]
  apply spec_bind (reflect ha); rintro v ⟨hv,_,_⟩
  take_ok (nonneg hv) with q hq; split
  · have pos := (hq.mp (by assumption)).trans ((interval _ _).mp hv.mem).1
    apply spec_bind zeroBall; intro o ho
    take_ok (root_spec hv.toHolds p hp run hr) with y hy
    have eq := Rules.squareRootNegativeReal _ pos; rw [neg_neg] at eq; unfold rootC; rw [eq]; simp [box,ho,hy]
  take_ok (magnitude_spec ha (by omega)) with m hm
  take_ok (rootUp (hm.1.bd (by omega)) hr) with d hd
  have le : √‖(x:ℂ)‖ ≤ real d := by
    apply _root_.le_trans _ hd.2; apply Real.sqrt_le_sqrt; simpa [hm.2] using absMember ha.toHolds
  rw [zero_def,bind_ok]; take_ok (zeroDisk hd.1 le) with y hy
  take_ok (diskClamp hy (by simp)) with z hz; simp [cloneBall,box,hz]

abbrev RootInput (x : ℝ) (a : B) := Window (-3145728) 3145728 x a

theorem nearOrigin {z : ℂ} {a : complex.Complex} {run} (ha : RootInput z.re a.real) (hb : RootInput z.im a.imaginary)
    (up : Bool) (side : up = true → 0 ≤ z.im) (hr : ready (some run)) :
    near_origin a up run ⦃ success (box (rootC z)) ⦄ := by
  have := limit_eq; unfold near_origin
  take_ok (magnitude_spec ha (by omega)) with m hm
  take_ok (magnitude_spec hb (by omega)) with n hn
  take_ok (band_mul hm.1 hm.1 (by omega) (by omega) run hr) with x hx
  take_ok (band_mul hn.1 hn.1 (by omega) (by omega) run hr) with y hy
  take_ok (band_add hx.1 hy.1 (by omega)) with q hq
  take_ok (rootUp (hq.1.bd (by omega)) hr) with r er
  take_ok (rootUp er.1 hr) with d hd
  have le : √‖z‖ ≤ real d := by
    apply _root_.le_trans _ hd.2; apply Real.sqrt_le_sqrt; apply _root_.le_trans _ er.2
    rw [Complex.norm_def,hq.2,hx.2,hy.2,hm.2,hn.2,Complex.normSq_apply]
    apply Real.sqrt_le_sqrt; apply add_le_add
    · simpa only [← sq,sq_abs] using mul_self_le_mul_self (abs_nonneg _) (absMember ha.toHolds)
    · simpa only [← sq,sq_abs] using mul_self_le_mul_self (abs_nonneg _) (absMember hb.toHolds)
  rw [zero_def,bind_ok]; take_ok (zeroDisk hd.1 le) with v hv
  rw [cloneBall,bind_ok]; cases up
  · take_ok (clamp hv.1 (by rw [rootRe]; positivity)) with b h; simp [box,h,hv.2]
  · take_ok (diskClamp hv (side rfl)) with b h; simp [cloneBall,box,h]
end Cedar.Verified.Interval
