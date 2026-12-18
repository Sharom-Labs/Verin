module
public import Verin.Verified.Atan.Reciprocal
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Atan
open Enclosure Exp Real

theorem restore {m : D} (hm : Bounded m) {w e : U64} (sw : w.val ≤ 1048576) (se : e.val ≤ 8*limit+10)
    {v : Integer} (h : Approx w.val (arctan |real m|) e.val v) :
    (do let b ← dyadic.Dyadic.is_negative m
        if b then do let z ← Integer.negate v; ok (core.result.Result.Ok (z,e))
        else ok (core.result.Result.Ok (v,e)))
    ⦃ success (fun z => Log.Output (arctan (real m)) z.1 z.2 w) ⦄ := by
  have := limit_eq
  have fit := (size h (by exact_mod_cast (show e.val ≤ 2^32 by omega))).trans_le
    (Nat.pow_le_pow_right (by decide) (show w.val+34 ≤ w.val+129 by omega))
  simp only [dyadic.Dyadic.is_negative,negative_eq _ hm.mant,bind_ok,decide_eq_true_eq,← real_lt]
  split
  · rename_i neg; apply spec_bind (negate_spec _ h.good); rintro z ⟨hz,ez⟩
    simp only [spec_ok,success_ok]; refine ⟨sw,hz,by simpa [ez] using fit,?_⟩
    have a := h.close; rw [abs_of_neg neg,arctan_neg,mul_neg] at a
    rw [ez,Int.cast_neg,← abs_neg,neg_sub]; simpa [sub_neg_eq_add,add_comm] using a
  · rename_i pos; rw [abs_of_nonneg (le_of_not_gt pos)] at h
    simp only [spec_ok,success_ok]; exact ⟨sw,h.good,fit,h.close⟩

set_option maxHeartbeats 1800000 in
theorem point {cache eighth plan run} (env : Environment cache eighth plan run) (hr : ready (some run))
    {m : D} (hm : Bounded m) (em : m.exponent.val ≤ 1048576) (nz : real m ≠ 0)
    (w : U64) (pw : 8 ≤ w.val) (hw : w.val ≤ 1048576) :
    inverse_tangent.point cache eighth m w run ⦃ success (fun z => Log.Output (arctan (real m)) z.1 z.2 w) ⦄ := by
  have lim := limit_eq; have sp := space
  unfold inverse_tangent.point
  apply spec_bind (pow_two w (by omega)); rintro u ⟨hu,_,eu⟩
  have ab : dyadic.Dyadic.abs m ⦃ b => Bounded b ∧ real b = |real m| ∧ b.exponent.val ≤ 1048576 ⦄ := by
    have t := magnitude_abs m hm
    unfold dyadic.Dyadic.abs at *
    cases e : Integer.abs m.mantissa <;> simp [e] at t ⊢
    exact ⟨t.1,t.2,em⟩
  apply spec_bind ab; rintro b ⟨hb,eb,le⟩
  apply spec_bind (from_dyadic b hb w (by omega) le); intro a ha; rw [eb] at ha
  have pa : 0 ≤ value a := by
    have t := (abs_le.mp ha.close).1
    have p : 0 < |real m| * 2^w.val := mul_pos (abs_pos.mpr nz) (by positivity)
    have : (-1:ℤ) < value a := by exact_mod_cast (show (-1:ℝ) < value a by linarith)
    omega
  apply spec_bind (gt ha.good hu); intro c ec; simp only [ec,decide_eq_true_eq]; split
  · rename_i lt
    take_ok (inverse hw ha.good ha.small hu eu lt run hr) with q hq
    take_ok (reduce env hr w pw hw hq.1) with pair he
    obtain ⟨v,e⟩ := pair; obtain ⟨hv,se⟩ := he; simp only at hv se; simp
    step as ⟨k,hk⟩; obtain ⟨_,_,tr⟩ := env.pi
    take_ok (Trig.cached tr k (by omega)) with l hl
    have ll := bits_le hl.good (hl.size le_rfl)
    have lv := bits_le hv.good (size hv (by exact_mod_cast (show e.val ≤ 2^32 by omega)))
    apply spec_bind (integer_subtract_spec l v hl.good hv.good (has_room (by omega)) (has_room (by omega)))
    rintro r ⟨hr',er⟩; unfold constants.CONSTANT_ERROR
    step as ⟨i,hi⟩; step as ⟨d,hd⟩; rw [hk] at hl
    apply restore hm hw (by omega)
    exact reciprocal ha (by rw [eu] at lt; exact _root_.lt_trans (by positivity) lt) pw hq.2 hv hl hr' er (by omega)
  · take_ok (reduce env hr w pw hw (x := a) ⟨ha.good,pa,by omega⟩) with pair he
    obtain ⟨v,e⟩ := pair; obtain ⟨hv,se⟩ := he; simp only at hv se; simp
    step as ⟨d,hd⟩; apply restore hm hw (by omega); exact direct ha hv hd
end Verin.Verified.Atan
