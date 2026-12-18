module
public import Verin.Verified.Interval.Window
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Interval
open Enclosure Exp Real

open dyadic

theorem sign {a} (ha : Bounded a) : Dyadic.signum a ⦃ i =>
    (real a < 0 ∧ i = (-1)#i32) ∨ (real a = 0 ∧ i = 0#i32) ∨ (0 < real a ∧ i = 1#i32) ⦄ := by
  rcases lt_or_ge (real a) 0 with h|h
  · apply spec_mono (signum_spec _ ha.mant); intro i hi
    rw [Int.sign_eq_neg_one_of_neg ((real_lt a).mp h)] at hi; exact .inl ⟨h,by scalar_tac⟩
  apply spec_mono (sign_spec _ ha h); intro i hi; right
  rcases hi with ⟨z,e⟩|⟨p,e⟩
  · exact .inl ⟨z,by scalar_tac⟩
  · exact .inr ⟨p,by scalar_tac⟩

theorem cmp {a b} (ha : Bounded a) (hb : Bounded b) :
    Dyadic.Insts.CoreCmpOrd.cmp a b ⦃ o => o = compare (real a) (real b) ⦄ := by
  unfold Dyadic.Insts.CoreCmpOrd.cmp
  apply spec_bind (sign ha); intro i hi
  apply spec_bind (sign hb); intro j hj
  rcases hi with ⟨xa,rfl⟩|⟨xa,rfl⟩|⟨xa,rfl⟩ <;> rcases hj with ⟨xb,rfl⟩|⟨xb,rfl⟩|⟨xb,rfl⟩
  · rw [ite_eq_right (by decide),ite_eq_right (by decide)]
    apply spec_bind (compare_mag a b ha hb (mt (real_zero a).mpr (by linarith)) (mt (real_zero b).mpr (by linarith)))
    intro o eo
    rw [ite_eq_right (by decide),eo,abs_of_neg xa,abs_of_neg xb]
    rcases _root_.lt_trichotomy (real a) (real b) with l|l|l
    · rw [compare_lt_iff_lt.mpr l,compare_gt_iff_gt.mpr (neg_lt_neg l)]; simp [dyadic.reverse]
    · simp [l,dyadic.reverse]
    · rw [compare_gt_iff_gt.mpr l,compare_lt_iff_lt.mpr (neg_lt_neg l)]; simp [dyadic.reverse]
  · rw [ite_eq_left (by decide),compare_lt_iff_lt.mpr (by linarith)]; simp [core.cmp.impls.OrdI32.cmp]; decide
  · rw [ite_eq_left (by decide),compare_lt_iff_lt.mpr (by linarith)]; simp [core.cmp.impls.OrdI32.cmp]; decide
  · rw [ite_eq_left (by decide),compare_gt_iff_gt.mpr (by linarith)]; simp [core.cmp.impls.OrdI32.cmp]; decide
  · rw [ite_eq_right (by decide),ite_eq_left (by decide),xa,xb]; simp
  · rw [ite_eq_left (by decide),compare_lt_iff_lt.mpr (by linarith)]; simp [core.cmp.impls.OrdI32.cmp]; decide
  · rw [ite_eq_left (by decide),compare_gt_iff_gt.mpr (by linarith)]; simp [core.cmp.impls.OrdI32.cmp]; decide
  · rw [ite_eq_left (by decide),compare_gt_iff_gt.mpr (by linarith)]; simp [core.cmp.impls.OrdI32.cmp]; decide
  · rw [ite_eq_right (by decide),ite_eq_right (by decide)]
    apply spec_bind (compare_mag a b ha hb (mt (real_zero a).mpr (by linarith)) (mt (real_zero b).mpr (by linarith)))
    intro o eo
    rw [ite_eq_left (by decide)]; simp [eo,abs_of_pos xa,abs_of_pos xb]

theorem cmp_lt {a b} (ha : Bounded a) (hb : Bounded b) :
    core.cmp.PartialOrd.lt.trait_default Dyadic.Insts.CoreCmpPartialOrdDyadic a b
    ⦃ r => r = decide (real a < real b) ⦄ := by
  simp only [core.cmp.PartialOrd.lt.trait_default,core.cmp.PartialOrd.lt.default,core.cmp.PartialOrd.lt_body,
    Dyadic.Insts.CoreCmpPartialOrdDyadic.partial_cmp]
  have t := cmp ha hb
  cases e : Dyadic.Insts.CoreCmpOrd.cmp a b <;> simp [e] at t
  simp [t,compare_lt_iff_lt]

theorem cmp_gt {a b} (ha : Bounded a) (hb : Bounded b) :
    core.cmp.PartialOrd.gt.trait_default Dyadic.Insts.CoreCmpPartialOrdDyadic a b
    ⦃ r => r = decide (real a > real b) ⦄ := by
  simp only [core.cmp.PartialOrd.gt.trait_default,core.cmp.PartialOrd.gt.default,core.cmp.PartialOrd.gt_body,
    Dyadic.Insts.CoreCmpPartialOrdDyadic.partial_cmp]
  have t := cmp ha hb
  cases e : Dyadic.Insts.CoreCmpOrd.cmp a b <;> simp [e] at t
  simp [t,compare_gt_iff_gt]

theorem cmp_ge {a b} (ha : Bounded a) (hb : Bounded b) :
    core.cmp.PartialOrd.ge.trait_default Dyadic.Insts.CoreCmpPartialOrdDyadic a b
    ⦃ r => r = decide (real a ≥ real b) ⦄ := by
  simp only [core.cmp.PartialOrd.ge.trait_default,core.cmp.PartialOrd.ge.default,core.cmp.PartialOrd.ge_body,
    Dyadic.Insts.CoreCmpPartialOrdDyadic.partial_cmp]
  have t := cmp ha hb
  cases e : Dyadic.Insts.CoreCmpOrd.cmp a b <;> simp [e] at t
  simp [t,compare_gt_iff_gt,_root_.le_iff_lt_or_eq]; simp only [eq_comm]

theorem cmp_le {a b} (ha : Bounded a) (hb : Bounded b) :
    core.cmp.PartialOrd.le.trait_default Dyadic.Insts.CoreCmpPartialOrdDyadic a b
    ⦃ r => r = decide (real a ≤ real b) ⦄ := by
  simp only [core.cmp.PartialOrd.le.trait_default,core.cmp.PartialOrd.le.default,core.cmp.PartialOrd.le_body,
    Dyadic.Insts.CoreCmpPartialOrdDyadic.partial_cmp]
  have t := cmp ha hb
  cases e : Dyadic.Insts.CoreCmpOrd.cmp a b <;> simp [e] at t
  simp [t,compare_lt_iff_lt,_root_.le_iff_lt_or_eq]
end Verin.Verified.Interval
