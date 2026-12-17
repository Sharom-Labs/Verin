module
public import Cedar.Verified.Ball.Compare
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

theorem sign_spec (a : D) (ha : Bounded a) (pa : 0 ≤ real a) :
    dyadic.Dyadic.signum a ⦃ s => (real a = 0 ∧ s.val = 0) ∨ (0 < real a ∧ s.val = 1) ⦄ := by
  apply spec_mono (signum_spec _ ha.mant); intro s es
  have := (real_lt a).not.mp (_root_.not_lt.mpr pa)
  rcases pa.eq_or_lt with z|p
  · have e := (real_zero a).mp z.symm; exact .inl ⟨z.symm,by simp [es,e]⟩
  · have := mt (real_zero a).mpr p.ne'
    exact .inr ⟨p,es.trans (Int.sign_eq_one_of_pos (by omega))⟩

theorem cmp_pos (a b : D) (ha : Bounded a) (hb : Bounded b) (pa : 0 ≤ real a) (pb : 0 ≤ real b) :
    dyadic.Dyadic.Insts.CoreCmpOrd.cmp a b ⦃ o => o = compare (real a) (real b) ⦄ := by
  unfold dyadic.Dyadic.Insts.CoreCmpOrd.cmp
  apply spec_bind (sign_spec a ha pa); intro i hi
  apply spec_bind (sign_spec b hb pb); intro j hj
  rcases hi with ⟨za,si⟩|⟨xa,si⟩ <;> rcases hj with ⟨zb,sj⟩|⟨xb,sj⟩
  · rw [ite_eq_right (by scalar_tac),ite_eq_left (by scalar_tac)]; simp [za,zb]
  · rw [ite_eq_left (by scalar_tac),za,compare_lt_iff_lt.mpr xb]; simp [core.cmp.impls.OrdI32.cmp,si,sj]; decide
  · rw [ite_eq_left (by scalar_tac),zb,compare_gt_iff_gt.mpr xa]; simp [core.cmp.impls.OrdI32.cmp,si,sj]; decide
  · rw [ite_eq_right (by scalar_tac),ite_eq_right (by scalar_tac)]
    apply spec_bind (compare_mag a b ha hb (mt (real_zero a).mpr xa.ne') (mt (real_zero b).mpr xb.ne'))
    intro o eo; rw [ite_eq_left (by scalar_tac)]; simp [eo,abs_of_nonneg pa,abs_of_nonneg pb]

theorem contains_zero (a : B) (ha : Bounded a.midpoint) (ra : Radius a.radius) :
    ball.Ball.contains_zero a ⦃ z => z = true ↔ |real a.midpoint| ≤ real a.radius ⦄ := by
  unfold ball.Ball.contains_zero
  apply spec_bind (magnitude_abs _ ha); rintro d ⟨hd,ed⟩
  simp only [core.cmp.PartialOrd.le.trait_default,core.cmp.PartialOrd.le.default,core.cmp.PartialOrd.le_body,
    dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic.partial_cmp]
  have h := cmp_pos d a.radius hd ra.bd (by rw [ed]; positivity) ra.pos
  cases e : dyadic.Dyadic.Insts.CoreCmpOrd.cmp d a.radius <;> simp [e] at h
  simp [h,ed,compare_lt_iff_lt,_root_.le_iff_lt_or_eq]

structure Lower (x : ℝ) (r : D) : Prop extends Radius r where
  positive : 0 < real r
  bound : real r ≤ x

theorem lower_of {x : ℝ} {z : D × Ordering} (h : Rounded x rp.val .TowardNegativeInfinity z)
    (pos : 0 < x) : Lower x z.1 := by
  have l := h.sign.1 pos
  exact ⟨⟨h.good,by rw [← rp_eq]; exact h.short,l.le⟩,l,h.lower (h.bounded rp_le).cap⟩

theorem lower_abs (a : D) (ha : Bounded a) (pos : 0 < |real a|) :
    ball.bounds.magnitude_lower a ⦃ success (Lower |real a|) ⦄ := by
  unfold ball.bounds.magnitude_lower
  apply spec_bind (magnitude_abs _ ha); rintro m ⟨hm,em⟩
  take_ok (dyadic_round m hm.toCanonical hm.cap rp .TowardNegativeInfinity) with z hz
  rw [em] at hz; cases z; simp; exact lower_of hz pos

theorem lower_sub (a b : D) (ha : Bounded a) (hb : Bounded b) (pos : real b < real a) :
    ball.bounds.subtract_lower a b ⦃ success (Lower (real a-real b)) ⦄ := by
  unfold ball.bounds.subtract_lower rounded.Dyadic.subtract_rounded
  rw [Aeneas.Std.bind_assoc]; apply spec_bind (negate b hb); rintro d ⟨hd,ed⟩
  take_ok (add_round _ _ ha hd rp rp_le .TowardNegativeInfinity) with z hz
  rw [ed,← sub_eq_add_neg] at hz; cases z; simp; exact lower_of hz (sub_pos.mpr pos)

theorem lower_mul (a b : D) (ha : Radius a) (hb : Radius b) (pa : 0 < real a) (pb : 0 < real b)
    (run : Exec) (hr : ready (some run)) :
    ball.bounds.multiply_lower a b run ⦃ success (Lower (real a*real b)) ⦄ := by
  unfold ball.bounds.multiply_lower
  take_ok (product_round _ _ ha.bd hb.bd rp .TowardNegativeInfinity run hr) with z hz
  cases z; simp; exact lower_of hz (mul_pos pa pb)

theorem upper_div (a b : D) (ha : Radius a) (hb : Radius b) (run : Exec) (hr : ready (some run)) :
    ball.bounds.divide_upper a b run ⦃ success (Upper (real a/real b)) ⦄ := by
  unfold ball.bounds.divide_upper
  take_ok (div_round _ _ ha.bd hb.bd rp rp_le .TowardPositiveInfinity run hr) with z hz
  cases z; simp; exact upper_of hz (div_nonneg ha.pos hb.pos)
end Cedar.Verified.Enclosure
