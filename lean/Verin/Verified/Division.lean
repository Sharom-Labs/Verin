module
public import Verin.Verified.Knuth
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer
namespace Verin.Verified

theorem divide_vec (v w : Words) (hv : normalized v.val) (hw : normalized w.val)
    (pos : 0 < mag w.val) (sv : v.val.length < Usize.max) (sw : w.val.length < Usize.max)
    (run : Run) (hr : ready run) : magnitude.division.divide v.deref w.deref run
    ⦃ divided (mag v.val) (mag w.val) ⦄ := by
  simpa [alloc.vec.Vec.deref] using divide_all v.deref w.deref
    (by simpa [alloc.vec.Vec.deref] using hv) (by simpa [alloc.vec.Vec.deref] using hw)
    (by simpa [alloc.vec.Vec.deref] using pos) (by simpa [alloc.vec.Vec.deref] using sv)
    (by simpa [alloc.vec.Vec.deref] using sw) run hr

theorem unsigned_division (a b : Integer) (nz : value b ≠ 0)
    (sa : limbs a < Usize.max) (sb : limbs b < Usize.max) (run : verin_execution.run.Run)
    (hr : ready (some run)) : UnsignedDivision a b run := by
  intro v w hv hw _ ew lv lw
  exact divide_vec v w hv hw (by omega) (by omega) (by omega) _ hr

@[step] theorem divide_floor_spec (a b : Integer) (ha : valid a) (hb : valid b) (nz : value b ≠ 0)
    (sa : limbs a < Usize.max) (sb : limbs b < Usize.max) (run : verin_execution.run.Run)
    (hr : ready (some run)) : arithmetic.Integer.divide_floor a b run ⦃ quotient (value a) (value b) ⦄ :=
  signed_division a b ha hb nz sa sb run (unsigned_division a b nz sa sb run hr)

example (run : verin_execution.run.Run) (hr : ready (some run)) :
    arithmetic.Integer.divide_floor big big run ⦃ quotient (2^64) (2^64) ⦄ := by
  have sz : limbs big < Usize.max := by simp [limbs,big]; scalar_tac
  simpa [value,big,mag,low] using divide_floor_spec big big big_valid big_valid
    (by simp [value,big,mag,low]) sz sz run hr

end Verin.Verified
