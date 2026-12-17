module
public import Cedar.Verified.Interval.Sech
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Interval
open Enclosure Exp Real

open hyperbolic

theorem threshold (p : U64) (hp : p.val ≤ 1048576) : saturation p
    ⦃ d => Bounded d ∧ real d = (↑(p.val+24 : Nat) : ℝ) ⦄ := by
  have := limit_eq; have g := guard
  unfold saturation; step as ⟨w,hw⟩; apply spec_bind (unsigned w); rintro i ⟨hi,_,ei,fi⟩
  apply spec_mono (from_integer _ hi (by omega) fi); rintro d ⟨hd,pr,ed,_⟩
  exact ⟨⟨hd,pr.mono (by omega)⟩,by rw [ed,ei,show w.val = p.val+24 by omega,Int.cast_natCast]⟩

theorem sat {x m : ℝ} (p : U64) (hp : p.val ≤ 1048576)
    (le : ↑(p.val+24 : Nat) ≤ if m < 0 then -x else x) :
    saturated (decide (m < 0)) p ⦃ success (Holds (tanh x)) ⦄ := by
  have := limit_eq; have g := guard
  unfold saturated; step as ⟨w,hw⟩
  apply spec_bind (UScalar.hcast_inBounds_spec .I64 w (by scalar_tac)); intro j hj
  step as ⟨k,hk⟩; step as ⟨t,ht⟩
  apply spec_bind (powBand t (-4194304) 1048576 (by scalar_tac) (by scalar_tac)); rintro d ⟨bd,ed⟩
  rw [Enclosure.one_eq,bind_ok]
  take_ok (band_sub (single_band.mono (by decide) le_rfl) bd (by omega)) with b hb
  have h := saturatedError (n := p.val+24) (by omega) le
  have e : unit (-↑(p.val+24 : Nat)) = real d*2 := by
    rw [ed,show -↑(p.val+24 : Nat) = t.val+1 by scalar_tac,unit_add,show unit 1 = 2 by simp [unit]]
  rw [e] at h; have eb := hb.2; rw [one_val] at eb
  simp only [decide_eq_true_eq]; split
  · rename_i n; rw [ite_eq_left n,tanh_neg] at h
    apply spec_bind (negate _ (hb.1.bd (by omega))); rintro v ⟨hv,ev⟩
    apply new_ball _ _ hv (bd.bd (by omega)); rw [abs_le]; constructor <;> linarith [neg_one_lt_tanh x]
  · rename_i n; rw [ite_eq_right n] at h
    rw [bind_ok]; apply new_ball _ _ (hb.1.bd (by omega)) (bd.bd (by omega))
    rw [abs_le]; constructor <;> linarith [tanh_lt_one x]

theorem exactInput {a} (ha : Band (-1048576) 1048576 a) : ball.Ball.from_dyadic a ⦃ InputBall (real a) ⦄ := by
  have h := point a (ha.bd (by rw [limit_eq]; decide))
  simp only [ball.Ball.from_dyadic,zero_def,bind_ok,spec_ok] at *
  exact ⟨⟨h,ha,zero_band⟩,by simp⟩

theorem doubleInput {a} (ha : Band (-1048576) 1048575 a) : dyadic.Dyadic.multiply_by_power_of_two a 1#i64
    ⦃ success (fun d => Band (-1048576) 1048576 d ∧ real d = 2*real a) ⦄ := by
  apply spec_mono (shift_dyadic _ (ha.bd (by rw [limit_eq]; decide)) 1#i64); intro r h b e
  obtain ⟨hb,eb,_⟩ := h b e
  rw [show unit (1#i64:I64).val = 2 by change unit 1 = _; simp [unit],mul_comm] at eb
  refine ⟨⟨hb.toCanonical,?_,?_⟩,eb⟩
  · obtain ⟨z,hz⟩ := ha.grid; exact ⟨2*z,by rw [eb,hz]; push_cast; ring⟩
  · rw [eb,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),show (1048576:ℤ) = 1+1048575 by decide,unit_add,
        show unit 1 = 2 by simp [unit]]; exact mul_lt_mul_of_pos_left ha.high (by norm_num)
end Cedar.Verified.Interval
