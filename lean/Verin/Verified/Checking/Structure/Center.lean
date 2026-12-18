module
public import Verin.Verified.Checking.Structure.Recombination
public import Verin.Verified.Division
public import Verin.Verified.Capacity
public import Verin.Extracted.Checking.Gaussian
import all Verin.Extracted.Checking.Gaussian

@[expose] public section
namespace Verin.Verified.Checking.Structure
open Aeneas Std Result WP verin_arithmetic integer

private theorem integer_gt {a b : Integer} (ha : valid a) (hb : valid b) :
    core.cmp.PartialOrd.gt.trait_default Integer.Insts.CoreCmpPartialOrdInteger a b
    ⦃ r => r = decide (value b < value a) ⦄ := by
  simp only [core.cmp.PartialOrd.gt.trait_default,core.cmp.PartialOrd.gt.default,core.cmp.PartialOrd.gt_body,
    Integer.Insts.CoreCmpPartialOrdInteger.partial_cmp]
  have t := cmp_spec a b ha hb
  cases e : Integer.Insts.CoreCmpOrd.cmp a b <;> simp [e] at t
  simp [t,compare_gt_iff_gt]

/-- The extracted signed remainder adjustment produces a valid centered
representative congruent to the input, including the positive midpoint. -/
theorem centered_coefficient_sound (x m : Integer) (hx : valid x) (hm : valid m)
    (sx : limbs x < Usize.max) (sm : limbs m < Usize.max) (pos : 0 < value m)
    (run : verin_execution.run.Run) (hr : ready (some run)) :
    verin_checking.core.irreducible.centered_coefficient x m run
      ⦃ out => ∃ r, out = .Ok r ∧ valid r ∧
        (-(value m) < 2*value r ∧ 2*value r ≤ value m) ∧ value m ∣ value x - value r ⦄ := by
  unfold verin_checking.core.irreducible.centered_coefficient
  apply spec_bind (divide_floor_spec x m hx hm pos.ne' sx sm run hr)
  rintro _ ⟨q,r,rfl,_,vr,eq,bound⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have rr : 0 ≤ value r ∧ value r < value m := by
    rcases bound with h|h <;> omega
  have cap : room r := has_room ((limbs_mono vr (by omega)).trans_lt sm)
  apply spec_bind (integer_add_spec r r vr vr cap cap)
  rintro a ⟨va,ea⟩
  apply spec_bind (integer_gt va hm)
  intro b hb
  rw [hb,ea]
  split
  · rename_i t
    have gt : value m < 2*value r := by simpa [two_mul] using t
    apply spec_bind (integer_subtract_spec r m vr hm cap (has_room sm))
    rintro z ⟨vz,ez⟩
    simp only [spec_ok]
    exact ⟨z,rfl,vz,by omega,⟨value q + 1,by rw [ez]; linear_combination -eq⟩⟩
  · rename_i t
    simp only [spec_ok]
    refine ⟨r,rfl,vr,?_,⟨value q,?_⟩⟩
    · have le : 2*value r ≤ value m := by simpa [two_mul] using t
      omega
    · linear_combination -eq

end Verin.Verified.Checking.Structure
