module
public import Cedar.Verified.Unique
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer
namespace Cedar.Verified

/-- The allocating shift has the same signed truncation law as the
    one-word path. At zero shift the old clone was just the input. -/
theorem truncation (x : Integer) (hx : valid x) (rx : room x) (s : U64) :
    bits.Integer.shift_right_toward_zero x s ⦃ z => valid z ∧
      value z = signed (decide (value x < 0)) ((value x).natAbs / 2^s.val) ⦄ := by
  unfold bits.Integer.shift_right_toward_zero
  split
  · rename_i e; subst s; rw [integer_clone]; simp only [spec_ok]
    refine ⟨hx,?_⟩
    simp [signed]; split
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]
  rw [negative_eq _ hx]; simp only [bind_ok]
  apply spec_bind (words_spec x hx rx)
  rintro ⟨a,_⟩ ⟨_,_,e⟩; simp only at e
  apply spec_bind (right_shift a s)
  rintro w ⟨nw,ew⟩
  simpa only [ew,e,signed] using pack (decide (value x < 0)) w nw

theorem truncation_dispatch (x : Integer) (hx : valid x) (rx : room x) (s p : U64)
    (fit : (value x).natAbs < 2^(p.val+s.val)) :
    (if p ≤ 63#u64 then bits.Integer.shift_right_small x s else bits.Integer.shift_right_toward_zero x s)
    ⦃ z => valid z ∧ value z = signed (decide (value x < 0)) ((value x).natAbs / 2^s.val) ⦄ := by
  split
  · apply short_truncation x hx rx
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add]
    exact fit.trans_le (Nat.pow_le_pow_right (by decide) (by scalar_tac))
  · exact truncation x hx rx s

/-- The old sticky surrogate was (2m+1) with one additional discarded bit.
    Quotient and half-bit are unchanged, and the lower bits cannot all vanish. -/
theorem sticky_surrogate (m s : Nat) (pos : 0 < s) :
    (2*m+1) / 2^(s+1) = m / 2^s ∧
    (2*m+1) / 2^s % 2 = m / 2^(s-1) % 2 ∧
    (2*m+1) % 2^s ≠ 0 := by
  have q (n : Nat) : (2*m+1) / 2^(n+1) = m / 2^n := by
    rw [pow_succ',← Nat.div_div_eq_div_mul]; congr 1; omega
  refine ⟨q s,?_,?_⟩
  · rw [← q (s-1),Nat.sub_add_cancel pos]
  · intro h
    have dv : 2 ∣ 2^s := dvd_pow_self _ (by omega)
    have := dv.trans (Nat.dvd_of_mod_eq_zero h); omega

/-- Rounding magnitude upward on a signed truncation needs no absolute
    value or sign restoration, including at the small/big boundary. -/
theorem bump_signed (x : Integer) (hx : valid x) (rx : room x) (b : Bool) (n : Nat)
    (e : value x = signed b n) :
    (if b then do let one ← Integer.ONE; arithmetic.Integer.subtract x one
     else do let one ← Integer.ONE; arithmetic.Integer.add x one)
    ⦃ z => valid z ∧ value z = signed b (n+1) ⦄ := by
  let one : Integer := ⟨.Small 1#i64⟩
  have eo : value one = 1 := rfl
  cases b
  · simp [Integer.ONE,Integer.small]
    apply spec_mono (integer_add_spec x one hx trivial rx trivial)
    rintro z ⟨hz,ez⟩; exact ⟨hz,by simp [ez,e,eo,signed]⟩
  · simp [Integer.ONE,Integer.small]
    apply spec_mono (integer_subtract_spec x one hx trivial rx trivial)
    rintro z ⟨hz,ez⟩; exact ⟨hz,by simp [ez,e,eo,signed]; omega⟩

end Cedar.Verified
