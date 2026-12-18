module
public import Verin.Verified.Atan.Difference
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Atan
open Enclosure Exp Real

structure UnitArg (w : Nat) (a : Integer) : Prop where
  good : valid a
  pos : 0 ≤ value a
  le : value a ≤ 2^w

theorem UnitArg.fit {w a} (h : UnitArg w a) : limbs a ≤ w+1 := by
  apply bits_le h.good; have := h.pos; have := h.le
  have t : (value a).natAbs ≤ 2^w := by exact_mod_cast (show ((value a).natAbs:ℤ) ≤ (2:ℤ)^w by have t := h.le; rw [← abs_of_nonneg h.pos,← Int.natCast_natAbs] at t; exact t)
  exact t.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem division {a b : Integer} (ha : valid a) (hb : valid b) (pb : 0 < value b)
    (sa : limbs a ≤ 4*limit) (sb : limbs b ≤ 4*limit) (w : U64) (hw : w.val ≤ limit)
    (run : Exec) (hr : ready (some run)) : fixed.quotient a b w run
    ⦃ success (fun q => valid q ∧ |reduced q w.val - (value a:ℝ)/value b| * 2^w.val ≤ 1 ∧
       ∃ r, floorLaw (value a * 2^w.val) (value b) (value q) r) ⦄ := by
  have := space; have := limit_eq
  unfold fixed.quotient fixed.shift_left
  apply spec_bind (left a ha w (by omega)); rintro c ⟨hc,ec⟩; have sc := shift_size hc ec
  apply spec_bind (divide_floor_spec c b hc hb pb.ne' (by omega) (by omega) run hr)
  rintro _ ⟨q,r,rfl,hq,_,law⟩; simp [core.result.Result.Insts.CoreOpsTry.branch]
  refine ⟨hq,?_,value r,by rw [← ec]; exact law⟩
  rw [reduced,Log.rescale,show (2:ℝ)^w.val*((value a:ℝ)/value b) = (value c:ℝ)/value b by rw [ec]; push_cast; ring]
  exact Log.floor_bound pb law

theorem residue {x a b : Integer} {j : U64} (lo : 0 ≤ value x)
    (ha : valid a) (hb : valid b) (sa : limbs a ≤ 4*limit) (sb : limbs b ≤ 4*limit)
    (w : U64) (hw : w.val ≤ limit) (pw : 8 ≤ w.val) (run : Exec) (hr : ready (some run))
    (near : |8*reduced x w.val-j.val| ≤ 1/2)
    (ea : value a = value x*2^3-2^w.val*j.val) (eb : value b = 2^w.val*2^3+value x*j.val) :
    fixed.quotient a b w run ⦃ success (fun z => valid z ∧ |reduced z w.val| ≤ 1/4 ∧
      |arctan (j.val/8)+arctan (reduced z w.val)-arctan (reduced x w.val)| * 2^w.val ≤ 1) ⦄ := by
  have pb : 0 < value b := by rw [eb]; positivity
  apply spec_mono (division ha hb pb sa sb w hw run hr); intro r h z e
  obtain ⟨hz,d,_⟩ := h z e
  have eq : (value a:ℝ)/value b = offset (reduced x w.val) j.val := by
    rw [ea,eb,offset,reduced]; push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]; field_simp
  rw [eq] at d
  exact ⟨hz,offset_error pw (by unfold reduced; positivity) (by positivity) near d⟩
end Verin.Verified.Atan
