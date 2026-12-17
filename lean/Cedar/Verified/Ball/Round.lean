module
public import Cedar.Verified.Ball.Shorter
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

/-- All four modes, including the sticky case used by division and square root.
    Errors make no enclosure claim. A successful return has the stated
    direction, sign, precision and error in units of the output binade. -/
theorem scaled_round (s : Scaled) (h : valid s.mantissa) (c : workspace (limbs s.mantissa))
    (safe : s.exponent.val ≤ 2^120) (sticky : Bool) (p : U64) (mode : Rounding) (x : ℝ)
    (inp : Input (value s.mantissa) s.exponent.val sticky p.val x) :
    Scaled.round s sticky p mode ⦃ success (Rounded x p.val mode) ⦄ := by
  unfold Scaled.round; split
  · simp
  have pos : 0 < p.val := by scalar_tac
  apply spec_bind (length _ h c); intro b hb
  split
  · have fit := hb.1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (show b.val ≤ p.val by scalar_tac))
    apply spec_bind (normalize _ h c _ (by omega)); intro r hr
    cases r with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok d =>
      rw [success_ok] at hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,spec_ok,success_ok]
      exact rounded_exact hr.toCanonical (hr.size.trans_lt fit) (hr.eq.trans (inp.short fit).symm) mode
  · step as ⟨k,hk⟩
    exact shorter _ h c _ safe _ _ _ (by scalar_tac) pos (by rwa [show p.val+k.val = b.val by scalar_tac]) mode x inp

theorem dyadic_round (d : D) (h : Canonical d) (c : workspace (limbs d.mantissa))
    (p : U64) (mode : Rounding) :
    dyadic.Dyadic.round d p mode ⦃ success (Rounded (real d) p.val mode) ⦄ := by
  unfold dyadic.Dyadic.round; split
  · simp
  have pos : 0 < p.val := by scalar_tac
  apply spec_bind (length _ h.mant c); intro b hb
  split
  · simp only [clone_eq,bind_ok,spec_ok,success_ok]
    exact rounded_exact h (hb.1.trans_le (Nat.pow_le_pow_right (by decide) (by scalar_tac))) rfl mode
  · apply spec_bind (IScalar.cast_inBounds_spec .I128 d.exponent (by scalar_tac)); intro e he
    step as ⟨k,hk⟩
    apply shorter _ h.mant c _ (by scalar_tac) _ _ _ (by scalar_tac) pos
      (by rwa [show p.val+k.val = b.val by scalar_tac])
    rw [he]; exact exact_input _ _ _

theorem Rounded.upper {x p d} (h : Rounded x p .TowardPositiveInfinity d) (c : workspace (limbs d.1.mantissa)) :
    x ≤ real d.1 := by
  have b := length _ h.good.mant c
  cases e : Integer.bit_length d.1.mantissa <;> simp [e] at b
  exact (h.error _ b).2

theorem Rounded.lower {x p d} (h : Rounded x p .TowardNegativeInfinity d) (c : workspace (limbs d.1.mantissa)) :
    real d.1 ≤ x := by
  have b := length _ h.good.mant c
  cases e : Integer.bit_length d.1.mantissa <;> simp [e] at b
  exact (h.error _ b).2
end Cedar.Verified.Enclosure
