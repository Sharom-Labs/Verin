module
public import Verin.Verified.Log.Normalize
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Log
open Enclosure Exp Real

/-- Shared conversion contract for the logarithm and the two trigonometric sums. -/
structure Output (x : ℝ) (v : Integer) (e w : U64) : Prop where
  scale : w.val ≤ 1048576
  good : valid v
  fit : (value v).natAbs < 2^(w.val+129)
  error : |(value v:ℝ)-2^w.val*x| ≤ e.val

theorem output_ball {x v e w} (h : Output x v e w) (i : I64) (hi : i.val = -(w.val:ℤ)) :
    fixed.to_ball v e i ⦃ success (Window (-1048606) 130 x) ⦄ := by
  have := limit_eq; have sw := h.scale
  unfold fixed.to_ball
  take_ok (components v h.good i (by omega) h.fit) with a ha
  apply spec_bind (unsigned e); rintro u ⟨hu,_,eu,fit⟩
  take_ok (components u hu i (by omega) fit) with b hb
  apply pack_ball (l := -1048576) (h := 129) (ha.1.mono (by omega) (by omega)) (hb.1.mono (by omega) (by omega)) (by omega)
  rw [ha.2,hb.2,eu,hi,unit,zpow_neg,zpow_natCast,← div_eq_mul_inv,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    abs_sub_comm,rescale,Int.cast_natCast]; exact h.error

structure Environment (cache : cachedType) (plan : logScaleType) (run : Exec) : Prop where
  lookup : ∀ w : U64, w.val ≤ 1048576 → cache w run ⦃ success (Provenance w) ⦄
  tuning : ∀ y k p, plan y k p ⦃ success (fun _ => True) ⦄

theorem cached_two {cache plan run} (env : Environment cache plan run) (w : U64) (hw : w.val ≤ 1048576) :
    cache w run ⦃ success (LogApprox w.val 3) ⦄ := by
  apply spec_mono (env.lookup w hw); intro r t v e
  obtain ⟨previous,s,k,z,hp,hs,es,computed,shifted⟩ := t v e
  have l := compute_log_two s hs previous hp
  rw [computed,spec_ok,success_ok,es] at l
  have c := cache_hit k l (by omega)
  rwa [shifted,spec_ok] at c

theorem finish_error {w y x k z m e v r a} (hy : Normal x y k)
    (hz : Transformed (real y) w z) (he : Estimate w (ratio (reduced z w)) m e)
    (hl : |(a:ℝ)-2^w*log 2| ≤ 3) (ev : (value v:ℝ) = value m + a*k.val)
    (er : (r:ℝ) = e.val + 5 + 3*|((k.val):ℝ)|) : |(value v:ℝ)-2^w*log x| ≤ r := by
  have t := hz.close; rw [← abs_of_pos (by positivity : (0:ℝ)<2^w),← abs_mul] at t
  have l := mul_le_mul_of_nonneg_right hl (abs_nonneg (k.val:ℝ)); rw [← abs_mul] at l
  rw [hy.eq,ev,er,abs_le]; rw [abs_le] at l t
  constructor <;> linarith [(abs_le.mp he.error).1,(abs_le.mp he.error).2]
end Verin.Verified.Log
