module
public import Verin.Verified.Ball.Result
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer dyadic scaled rounding
namespace Verin.Verified.Enclosure

theorem rest_spec (x : Integer) (hx : valid x) (rx : room x) (p : U64)
    (inside : 2^p.val ≤ (value x).natAbs) (sticky : Bool) :
    (if sticky then ok true else bits.Integer.magnitude_has_bits_below x p)
    ⦃ b => b = true ↔ sticky = true ∨ (value x).natAbs % 2^p.val ≠ 0 ⦄ := by
  cases sticky
  · simpa using inspect_tail x hx rx p inside
  · simp

theorem choose_spec_impl (m : Rounding) (neg half rest : Bool) (x : Integer) (hx : valid x)
    (rx : room x) (nz : 0 < (value x).natAbs) :
    (match m with
    | .Nearest => if half then if rest then ok true else bits.Integer.is_odd x else ok false
    | .TowardZero => ok false
    | .TowardPositiveInfinity => if half || rest then ok (decide (¬ neg = true)) else ok false
    | .TowardNegativeInfinity => if half || rest then ok neg else ok false)
    ⦃ b => b = choose m neg half rest (decide ((value x).natAbs % 2 = 1)) ⦄ := by
  have odd : bits.Integer.is_odd x ⦃ b => b = decide ((value x).natAbs % 2 = 1) ⦄ := by
    apply spec_mono (inspect_bit x hx rx 0#u64 (by simp; omega))
    intro b hb; simp at hb; exact Bool.eq_iff_iff.mpr (by simpa)
  cases m <;> cases half <;> cases rest <;> simp [choose,odd]

theorem increment (x : Integer) (hx : valid x) (rx : room x) (neg up : Bool) (q : Nat)
    (e : value x = signed neg q) :
    (if up then
      if neg then do let one ← Integer.ONE; arithmetic.Integer.subtract x one
      else do let one ← Integer.ONE; arithmetic.Integer.add x one
    else ok x) ⦃ z => valid z ∧ value z = signed neg (bump q up) ⦄ := by
  cases up
  · simp [hx,e,bump]
  · exact bump_signed x hx rx neg q e

theorem signed_abs (b : Bool) (q : Nat) : (signed b q).natAbs = q := by cases b <;> simp [signed]

set_option maxHeartbeats 1200000 in
theorem shorter (m : Integer) (hm : valid m) (cap : workspace (limbs m)) (e : I128)
    (safe : e.val ≤ 2^120) (sticky : Bool) (s p : U64) (sp : 0 < s.val) (pp : 0 < p.val)
    (len : Span (value m).natAbs (p.val+s.val)) (mode : Rounding) (x : ℝ)
    (inp : Input (value m) e.val sticky p.val x) :
    round_shorter m e sticky s p mode ⦃ success (Rounded x p.val mode) ⦄ := by
  have rm := has_room (x := m) (by have := cap.1; omega)
  have lo := (grid_bounds len pp).1
  have qp : 0 < (value m).natAbs / 2^s.val := by have := Nat.two_pow_pos p.val; omega
  unfold round_shorter
  rw [negative_eq _ hm]; simp only [bind_ok]
  apply spec_bind (truncation_dispatch m hm rm s p len.1)
  rintro t ⟨ht,et⟩
  have at' := congrArg Int.natAbs et; rw [signed_abs] at at'
  have rt := has_room (x := t) (by
    have l := limbs_mono ht (at'.le.trans (Nat.div_le_self _ _)); have := cap.1; omega)
  step as ⟨k,hk⟩
  have ks : k.val+1 = s.val := by omega
  have inside : 2^k.val ≤ (value m).natAbs := by
    have h := (Nat.le_div_iff_mul_le (Nat.two_pow_pos s.val)).mp qp
    exact (Nat.pow_le_pow_right (by decide) (show k.val ≤ s.val by omega)).trans (by omega)
  apply spec_bind (inspect_bit m hm rm k inside); intro half hh
  apply spec_bind (rest_spec m hm rm k inside sticky); intro rest hr
  have g := grid inp (by rwa [ks]) pp half rest hh hr
  rw [ks] at g
  rw [show (if half then ok true else ok rest) = ok (half || rest) by cases half <;> rfl,bind_ok]
  apply spec_bind (choose_spec_impl mode _ half rest t ht rt (by omega))
  intro up eu
  apply spec_bind (increment t ht rt _ up _ et)
  rintro z ⟨hz,ez⟩
  have cz : workspace (limbs z) := by
    apply cap.down (limbs_mono hz _)
    rw [ez,signed_abs]; unfold bump
    have q := (Nat.div_mul_le_self (value m).natAbs (2^s.val))
    have l := Nat.mul_le_mul_left ((value m).natAbs / 2^s.val) (Nat.pow_le_pow_right (by decide : 0 < 2) sp)
    change _ * 2 ≤ _ at l; split <;> omega
  apply spec_bind (UScalar.hcast_inBounds_spec .I128 s (by scalar_tac)); intro i hi
  step as ⟨f,hf⟩
  apply spec_bind (normalize z hz cz f (by scalar_tac)); intro r h
  cases r with
  | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok d =>
    rw [success_ok,show f.val = e.val+s.val by omega] at h
    have res := finish_round g pp mode _ _ eu z ez d h
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    unfold direction at res
    split_ifs at res ⊢ <;> simpa using res
end Verin.Verified.Enclosure
