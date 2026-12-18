module
public import Verin.Verified.Log.Error
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Log
open Enclosure Exp Real


theorem rescale (a b : ℝ) (w : Nat) : |a/2^w-b| * 2^w = |a-2^w*b| := by
  rw [← abs_of_pos (by positivity : (0:ℝ)<2^w),← abs_mul]
  rw [abs_of_pos (by positivity : (0:ℝ)<2^w)]; congr 1; field_simp

theorem floor_bound {a b q r : ℤ} (pos : 0 < b) (law : floorLaw a b q r) :
    |(q:ℝ) - a/(b:ℝ)| ≤ 1 := by
  obtain ⟨eq,h⟩ := law
  have pb : (0:ℝ) < b := by exact_mod_cast pos
  have pr : (0:ℝ) ≤ r := by exact_mod_cast (show 0 ≤ r by omega)
  have lt : (r:ℝ) < b := by exact_mod_cast (show r < b by omega)
  rw [← eq,abs_le]; push_cast; constructor
  · rw [le_sub_iff_add_le',← le_sub_iff_add_le,div_le_iff₀ pb]; linarith
  · rw [sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ pb]; linarith

structure Transformed (x : ℝ) (w : Nat) (z : Integer) : Prop where
  good : valid z
  small : |reduced z w| ≤ 1/4
  close : |ratio (reduced z w)-log x| * 2^w ≤ 5

set_option maxHeartbeats 1200000 in
theorem transform (y : D) (hy : Bounded y) (lo : 3/4 ≤ real y) (hi : real y ≤ 3/2)
    (w : U64) (hw : w.val ≤ limit) (pw : 8 ≤ w.val) (run : Exec) (hr : ready (some run)) :
    logarithm.transform y w run ⦃ success (Transformed (real y) w.val) ⦄ := by
  have lim := limit_eq; have sp := space
  have he : y.exponent.val ≤ 62 := by
    have le := abs_fit_exp (mt (real_zero y).mpr (by linarith : real y ≠ 0))
    have h : |real y| ≤ unit 1 := by norm_num [unit,abs_of_pos (by linarith : 0 < real y)]; linarith
    have := unit_mono.mp (le.trans h); omega
  unfold logarithm.transform fixed.quotient fixed.shift_left
  apply spec_bind (pow_two w (by omega)); rintro u ⟨hu,ru,eu⟩
  have su := bits_le hu (n := w.val+1) (by rw [eu,Int.natAbs_pow]; exact Nat.pow_lt_pow_right (by decide) (by omega))
  apply spec_bind (from_dyadic y hy w hw (by omega)); intro m hm
  have sm := hm.small; have rm := has_room (x := m) (by omega)
  apply spec_bind (integer_subtract_spec m u hm.good hu rm ru); rintro a ⟨ha,ea⟩
  apply spec_bind (integer_add_spec m u hm.good hu rm ru); rintro b ⟨hb,eb⟩
  have al : limbs a ≤ 3*limit+1 := by
    have x := (limbs_bound m).trans_le (weight_mono sm)
    have y := (limbs_bound u).trans_le (weight_mono (show limbs u ≤ 3*limit by omega))
    apply limbs_le ha; rw [ea,weight_add,show weight 1 = 2^64 by rfl]; omega
  have sb := sum_limbs hb eb
  apply spec_bind (left _ ha w (by omega)); rintro c ⟨hc,ec⟩; have sc := shift_size hc ec
  have big : (256:ℝ) ≤ 2^w.val := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) pw)
  have pos : (0:ℝ) < value m := by nlinarith [(abs_le.mp hm.close).1]
  have pb : 0 < value b := by rw [eb,eu]; exact add_pos (by exact_mod_cast pos) (by positivity)
  apply spec_bind (divide_floor_spec c b hc hb pb.ne' (by omega) (by omega) run hr)
  rintro _ ⟨q,r,rfl,hq,_,law⟩; simp [core.result.Result.Insts.CoreOpsTry.branch]
  have ey : |reduced m w.val-real y| * 2^w.val ≤ 1 := by rw [reduced,rescale,mul_comm]; exact hm.close
  have ez : |reduced q w.val-transformValue (reduced m w.val)| * 2^w.val ≤ 1 := by
    rw [reduced,rescale,show (2:ℝ)^w.val*transformValue (reduced m w.val) = (value c:ℝ)/value b by
      rw [ec,ea,eb,eu,transformValue,reduced]; push_cast; field_simp]
    exact floor_bound pb law
  obtain ⟨fz,close⟩ := transform_error pw lo hi ey ez
  exact ⟨hq,fz,close⟩
end Verin.Verified.Log
