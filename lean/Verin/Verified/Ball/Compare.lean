module
public import Verin.Verified.Ball.Quotient
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer dyadic scaled rounding
namespace Verin.Verified.Enclosure

theorem top_lt {a b : D} {i j : ℤ} (ta : Top a i) (tb : Top b j) (nz : value b.mantissa ≠ 0)
    (lt : i < j) : |real a| < |real b| := by
  have h := (unit_mono.mpr (show i+1 ≤ j by omega)).trans (tb.lower nz)
  rw [unit_add,show unit 1 = 2 by simp [unit]] at h; linarith [ta.upper]

theorem align_mag {x : Integer} {a : D} {k : Nat} {f : ℤ} (e : value x = value a.mantissa * 2^k)
    (eq : a.exponent.val = f+k) : |real a| = ((value x).natAbs : ℝ) * unit f := by
  rw [real_abs,e,eq,Int.natAbs_mul,Int.natAbs_pow,unit_add,unit_nat]
  push_cast; norm_num; ring

theorem compare_aligned {a b : D} {x y : View} (nx : normalized x.val) (ny : normalized y.val)
    (f : ℤ) (ex : |real a| = (mag x.val:ℝ)*unit f) (ey : |real b| = (mag y.val:ℝ)*unit f) :
    magnitude.compare x y ⦃ o => o = compare |real a| |real b| ⦄ := by
  rw [ex,ey]; apply spec_mono (magnitude_compare_spec _ _ nx ny); intro o eo; rw [eo]
  apply compare_transfer <;> rw [mul_lt_mul_iff_left₀ (unit_pos _)] <;> norm_cast

set_option maxHeartbeats 1000000 in
theorem compare_mag (a b : D) (ha : Bounded a) (hb : Bounded b)
    (na : value a.mantissa ≠ 0) (nb : value b.mantissa ≠ 0) :
    compare_magnitudes a b ⦃ o => o = compare |real a| |real b| ⦄ := by
  have la := ha.size; have lb := hb.size; have sz := space; have lim := limit_eq
  have wa := words_spec _ ha.mant (has_room (by omega))
  have wb := words_spec _ hb.mant (has_room (by omega))
  unfold compare_magnitudes
  apply spec_bind (top a ha); intro i hi; apply spec_bind (top b hb); intro j hj
  have ra := hi.range ha; have rb := hj.range hb
  split
  · simp only [spec_ok,core.cmp.impls.OrdI128.cmp]
    rcases lt_or_gt_of_ne (show i.val ≠ j.val by scalar_tac) with h|h
    · rw [compare_lt_iff_lt.mpr h,compare_lt_iff_lt.mpr (top_lt hi hj nb h)]
    · rw [compare_gt_iff_gt.mpr h,compare_gt_iff_gt.mpr (top_lt hj hi na h)]
  have eq : i.val = j.val := by scalar_tac
  split
  · rename_i same
    apply spec_bind wa; rintro ⟨x,_⟩ ⟨nx,_,ex⟩
    apply spec_bind wb; rintro ⟨y,_⟩ ⟨ny,_,ey⟩
    apply compare_aligned nx ny b.exponent.val <;> simp only at ex ey <;> rw [real_abs] <;> simp [same,ex,ey]
  split
  · signed_cast f hf; signed_cast g hg; step as ⟨d,hd⟩
    apply spec_bind (IScalar.hcast_inBounds_spec .U64 d (by scalar_tac)); intro k hk
    apply spec_bind (left _ ha.mant k (by omega)); rintro u ⟨hu,eu⟩
    have := shift_size hu eu
    apply spec_bind (words_spec u hu (has_room (by omega))); rintro ⟨x,_⟩ ⟨nx,_,ex⟩
    apply spec_bind wb; rintro ⟨y,_⟩ ⟨ny,_,ey⟩; simp only at ex ey
    apply compare_aligned nx ny b.exponent.val
    · rw [ex]; exact align_mag eu (by omega)
    · rw [ey,real_abs]
  · signed_cast f hf; signed_cast g hg; step as ⟨d,hd⟩
    apply spec_bind (IScalar.hcast_inBounds_spec .U64 d (by scalar_tac)); intro k hk
    apply spec_bind wa; rintro ⟨x,_⟩ ⟨nx,_,ex⟩
    apply spec_bind (left _ hb.mant k (by omega)); rintro u ⟨hu,eu⟩
    have := shift_size hu eu
    apply spec_bind (words_spec u hu (has_room (by omega))); rintro ⟨y,_⟩ ⟨ny,_,ey⟩; simp only at ex ey
    apply compare_aligned nx ny a.exponent.val
    · rw [ex,real_abs]
    · rw [ey]; exact align_mag eu (by omega)
end Verin.Verified.Enclosure
