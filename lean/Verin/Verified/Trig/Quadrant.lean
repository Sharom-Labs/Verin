module
public import Verin.Verified.Trig.Evaluate
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Trig
open Enclosure Exp Real


theorem negative {w x a e} (h : Log.Estimate w x a e) :
    Integer.negate a ⦃ b => Log.Estimate w (-x) b e ⦄ := by
  apply spec_mono (negate_spec a h.good); rintro b ⟨hb,eb⟩
  refine ⟨hb,by rw [eb,Int.natAbs_neg]; exact h.fit,?_⟩
  rw [eb,Int.cast_neg,mul_neg,neg_sub_neg,abs_sub_comm]; exact h.error

theorem period (t : ℝ) (k : ℤ) :
    sin (t+k*(π/2)) = sin (t+((k%4:ℤ):ℝ)*(π/2)) ∧
    cos (t+k*(π/2)) = cos (t+((k%4:ℤ):ℝ)*(π/2)) := by
  have e : ((k%4:ℤ):ℝ)+4*((k/4:ℤ):ℝ) = k := by exact_mod_cast Int.emod_add_mul_ediv k 4
  rw [show t+k*(π/2) = t+((k%4:ℤ):ℝ)*(π/2)+((k/4:ℤ):ℝ)*(2*π) by rw [← e]; ring,
    sin_add_int_mul_two_pi,cos_add_int_mul_two_pi]; exact ⟨rfl,rfl⟩

theorem rotate {w t a b e} (h : Pair t w a b e) (k : I64) : trigonometric.rotate a b k
    ⦃ p => Pair (t+k.val*(π/2)) w p.1 p.2 e ⦄ := by
  unfold trigonometric.rotate Pair
  obtain ⟨s,c⟩ := h; obtain ⟨es,ec⟩ := period t k.val
  rw [es,ec]
  step as ⟨i,hi⟩
  change i.val = k.val.tmod 4 at hi
  rw [Int.tmod_eq_emod] at hi
  have bound : -4 ≤ i.val ∧ i.val < 4 := by split at hi <;> norm_num at hi <;> omega
  step as ⟨j,hj⟩; step as ⟨q,hq⟩
  change j.val = i.val+4 at hj
  change q.val = j.val.tmod 4 at hq
  rw [Int.tmod_eq_emod_of_nonneg (by omega)] at hq
  have eq : q.val = k.val%4 := by split at hi <;> norm_num at hi <;> omega
  rcases show k.val%4 = 0 ∨ k.val%4 = 1 ∨ k.val%4 = 2 ∨ k.val%4 = 3 by omega with h|h|h|h
  · rw [show q = 0#i64 by apply IScalar.eq_of_val_eq; exact eq.trans h,h]; simp; exact (spec_ok (a,b)).mpr ⟨s,c⟩
  · rw [show q = 1#i64 by apply IScalar.eq_of_val_eq; exact eq.trans h,h]; simp [sin_add_pi_div_two,cos_add_pi_div_two]
    apply spec_bind (negative s); intro v hv; exact (spec_ok _).mpr ⟨c,hv⟩
  · rw [show q = 2#i64 by apply IScalar.eq_of_val_eq; exact eq.trans h,h]; norm_num; rw [show t+2*(π/2) = t+π by ring,sin_add_pi,cos_add_pi]
    apply spec_bind (negative s); intro v hv
    apply spec_bind (negative c); intro u hu; exact (spec_ok _).mpr ⟨hv,hu⟩
  · rw [show q = 3#i64 by apply IScalar.eq_of_val_eq; exact eq.trans h,h]; norm_num
    rw [show t+3*(π/2) = t+π+π/2 by ring,sin_add_pi_div_two,cos_add_pi_div_two,sin_add_pi,cos_add_pi,neg_neg]
    apply spec_bind (negative c); intro v hv; exact (spec_ok _).mpr ⟨hv,s⟩
end Verin.Verified.Trig
