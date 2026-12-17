module
public import Cedar.Verified.Ball.Root
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

theorem scaled_neg (a : Scaled) (ha : Light a) : Scaled.negate a ⦃ b => Light b ∧
    b.exponent = a.exponent ∧ scaledValue b = -scaledValue a ⦄ := by
  unfold Scaled.negate; apply spec_bind (negate_spec _ ha.good); rintro m ⟨hm,em⟩
  simp only [spec_ok]
  have le := limbs_mono (y := a.mantissa) hm (by simp [em])
  exact ⟨⟨hm,le.trans ha.small,ha.lower,ha.upper⟩,trivial,by simp [scaledValue,em]⟩

theorem scaled_sign (s : Scaled) (h : valid s.mantissa) : Scaled.signum s ⦃ i =>
    (i.val < 0 ↔ scaledValue s < 0) ∧ (i.val = 0 ↔ scaledValue s = 0) ∧ (0 < i.val ↔ 0 < scaledValue s) ⦄ := by
  apply spec_mono (signum_spec _ h); intro i hi
  have u := unit_pos s.exponent.val
  have l : scaledValue s < 0 ↔ value s.mantissa < 0 := by
    rw [scaledValue,← zero_mul (unit s.exponent.val),mul_lt_mul_iff_left₀ u]; norm_cast
  have g : 0 < scaledValue s ↔ 0 < value s.mantissa := by
    rw [scaledValue,← zero_mul (unit s.exponent.val),mul_lt_mul_iff_left₀ u]; norm_cast
  rw [l,g]; simp [scaledValue,u.ne',hi,Int.sign]; generalize value s.mantissa = m; cases m with
  | ofNat n => cases n <;> simp; omega
  | negSucc n => simp

theorem shift_dyadic (d : D) (hd : Bounded d) (e : I64) : dyadic.Dyadic.multiply_by_power_of_two d e
    ⦃ success (fun z => Bounded z ∧ real z = real d * unit e.val ∧
      (value z.mantissa).natAbs ≤ (value d.mantissa).natAbs) ⦄ := by
  simp only [dyadic.Dyadic.multiply_by_power_of_two,is_zero hd,zero_def,integer_clone,bind_ok,decide_eq_true_eq]
  split
  · rename_i z; simp [z,value]
  signed_cast i hi; signed_cast j hj; step as ⟨k,hk⟩
  apply spec_mono (normalize _ hd.mant hd.cap k (by scalar_tac))
  intro r h z ez; have t := h z ez
  exact ⟨⟨t.toCanonical,t.size.trans_lt hd.fit⟩,by rw [t.eq,hk,hi,hj,real,unit_add,mul_assoc],t.size⟩

theorem twice (d : D) (h : Radius d) : dyadic.Dyadic.multiply_by_power_of_two d 1#i64
    ⦃ success (fun z => Radius z ∧ real z = 2*real d) ⦄ := by
  apply spec_mono (shift_dyadic d h.bd _); intro r hr z ez
  obtain ⟨hz,e,l⟩ := hr z ez
  rw [show unit (1#i64 : I64).val = 2 by change unit 1 = 2; simp [unit],mul_comm] at e
  exact ⟨⟨hz.toCanonical,l.trans_lt h.short,by rw [e]; exact mul_nonneg (by norm_num) h.pos⟩,e⟩

theorem sqrt_error {x m r d : ℝ} (h : |x-m| ≤ r) (lo : r < m)
    (p : 0 < d) (le : d ≤ Real.sqrt (m-r)) :
    |Real.sqrt x - Real.sqrt m| ≤ r/(2*d) := by
  have a := abs_le.mp h
  have px : 0 ≤ x := by linarith
  have pm : 0 ≤ m := by linarith [abs_nonneg (x-m)]
  have l := le.trans (Real.sqrt_le_sqrt (show m-r ≤ x by linarith))
  have k := le.trans (Real.sqrt_le_sqrt (show m-r ≤ m by linarith [abs_nonneg (x-m)]))
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left (show 2*d ≤ Real.sqrt x+Real.sqrt m by linarith) (abs_nonneg _)).trans
  rw [← abs_of_nonneg (show 0 ≤ Real.sqrt x+Real.sqrt m by positivity),← abs_mul,
    mul_comm,← sq_sub_sq,Real.sq_sqrt px,Real.sq_sqrt pm]; exact h
end Cedar.Verified.Enclosure
