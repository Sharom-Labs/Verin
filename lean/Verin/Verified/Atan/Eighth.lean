module
public import Verin.Verified.Atan.Evaluate
public import Verin.Verified.Trig.Pi
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Atan
open Enclosure Exp Real

open constants

theorem size {w x e z} (h : Approx w (arctan x) e z) (le : e ≤ 2^32) : (value z).natAbs < 2^(w+34) := by
  have b := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := w)
  have a : |arctan x| ≤ 2 := by
    have t := arctan_mem_Ioo x; rw [abs_le]; constructor <;> linarith [t.1,t.2,pi_le_four]
  have k : ((value z).natAbs:ℝ) < 2^(w+34) := by
    rw [Nat.cast_natAbs,Int.cast_abs,pow_add]
    have l := (abs_sub_le (value z:ℝ) (2^w*arctan x) 0)
    rw [sub_zero,sub_zero,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^w)] at l
    linarith [h.close,mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ 2^w)]
  exact_mod_cast k

theorem drop {w : Nat} (n : U64) {x e z} (h : Approx (w+n.val) x e z) (r : room z) :
    fixed.shift_right z n ⦃ v => Approx w x (1+e/2^n.val) v ⦄ := by
  apply spec_mono (truncation z h.good r n); rintro v ⟨hv,ev⟩
  refine ⟨hv,?_⟩; rw [ev]
  apply (abs_sub_le _ _ _).trans; apply add_le_add (signed_floor _ _)
  rw [show (value z:ℝ)/2^n.val-2^w*x = (value z-2^(w+n.val)*x)/2^n.val by rw [pow_add]; field_simp,
      abs_div,abs_of_pos (by positivity : (0:ℝ)<2^n.val)]
  exact div_le_div_of_nonneg_right h.close (by positivity)

theorem finish {w : Nat} {x e z} (h : Approx (w+32) (arctan x) e z) (hw : w ≤ limit) (he : e ≤ 2^32) (u : U64) :
    truncate z u 32#u64 ⦃ success (Approx w (arctan x) 2) ⦄ := by
  have := space; have := limit_eq; have l := bits_le h.good (size h he)
  unfold truncate; step as ⟨i,hi⟩; split
  · simp
  apply spec_bind (Atan.drop (w := w) 32#u64 h (has_room (by omega))); intro a ha
  simp only [spec_ok,success_ok]; exact ⟨ha.good,ha.close.trans (by norm_num; linarith)⟩

theorem complement (x : ℝ) (hx : 0 ≤ x) : π/4 - arctan ((8-x)/(8+x)) = arctan (x/8) := by
  have t := arctan_add (x := 1) (y := -(x/8)) (by linarith)
  rw [arctan_one,arctan_neg,show (1 + -(x/8))/(1-1 * -(x/8)) = (8-x)/(8+x) by rw [div_eq_div_iff (by linarith) (by linarith)]; ring] at t
  linarith

theorem quarter {w : Nat} {v} (h : Trig.PiApprox (w-2) 3 v) (hw : 2 ≤ w) :
    Approx w (arctan 1) 3 v := by
  refine ⟨h.good,?_⟩; rw [arctan_one,show (2:ℝ)^w*(π/4) = 2^(w-2)*π by
    conv => lhs; rw [← Nat.sub_add_cancel hw,pow_add]
    ring]; exact h.close
end Verin.Verified.Atan
