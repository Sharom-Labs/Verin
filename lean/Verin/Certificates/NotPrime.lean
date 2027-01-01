module
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Primality.Lucas

/-! Proofs that a number isn't prime: a divisor, or a base whose powers
contradict Fermat's theorem or `x² = 1 → x = ± 1` (Miller 1976, Rabin 1980). The
second kind names no factor. -/
@[expose] public section
namespace Verin.Certificates.Primality
open Mathlib.Tactic.Primality

def checkDivisor (n divisor : ℕ) : Bool :=
  Nat.blt 1 divisor && Nat.blt divisor n && Nat.beq (n % divisor) 0

theorem not_prime_of_divisor {n divisor : ℕ} (h : checkDivisor n divisor = true) :
    ¬n.Prime := by
  simp only [checkDivisor, Bool.and_eq_true] at h
  obtain ⟨⟨large, small⟩, zero⟩ := h
  have hl : 1 < divisor := Nat.le_of_ble_eq_true large
  have hs : divisor < n := Nat.le_of_ble_eq_true small
  intro prime
  rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true zero)) with
    one | all
  · omega
  · omega

/-- No `b ^ (2 ^ i * d)` with `i < s` is `-1`. -/
def avoidsMinusOne (n b d : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => !Nat.beq (powMod b (2 ^ i * d) n) (n - 1) && avoidsMinusOne n b d i

/-- `n - 1 = 2 ^ s * d`. That `d` is odd isn't needed. -/
def checkStrongWitness (n b s d : ℕ) : Bool :=
  Nat.blt 2 n && !Nat.beq (b % n) 0 && Nat.beq (2 ^ s * d) (n - 1) &&
    !Nat.beq (powMod b d n) 1 && avoidsMinusOne n b d s

/-- In a field the square roots of 1 are 1 and -1. -/
theorem one_or_minusOne {K : Type*} [Field K] (x : K) : ∀ s : ℕ, x ^ 2 ^ s = 1 →
    x = 1 ∨ ∃ i < s, x ^ 2 ^ i = -1
  | 0, h => by
    rw [pow_zero, pow_one] at h
    exact .inl h
  | s + 1, h => by
    rw [pow_succ, pow_mul, pow_two] at h
    rcases mul_self_eq_one_iff.mp h with one | minus
    · rcases one_or_minusOne x s one with done | ⟨i, hi, e⟩
      · exact .inl done
      · exact .inr ⟨i, Nat.lt_succ_of_lt hi, e⟩
    · exact .inr ⟨s, Nat.lt_succ_self s, minus⟩

theorem avoidsMinusOne_spec {n b d : ℕ} : ∀ {s : ℕ}, avoidsMinusOne n b d s = true →
    ∀ i < s, powMod b (2 ^ i * d) n ≠ n - 1
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | s + 1, h, i, hi => by
    simp only [avoidsMinusOne, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with less | equal
    · exact avoidsMinusOne_spec h.2 i less
    · rw [equal]
      exact Nat.ne_of_beq_eq_false h.1

theorem not_prime_of_strongWitness {n b s d : ℕ} (h : checkStrongWitness n b s d = true) :
    ¬n.Prime := by
  simp only [checkStrongWitness, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨large, unit⟩, product⟩, first⟩, rest⟩ := h
  have hn : 2 < n := Nat.le_of_ble_eq_true large
  intro prime
  have : Fact n.Prime := ⟨prime⟩
  have nonzero : (b : ZMod n) ≠ 0 := by
    intro zero
    exact Nat.ne_of_beq_eq_false unit
      (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff b n).mp zero))
  have fermat : ((b : ZMod n) ^ d) ^ 2 ^ s = 1 := by
    rw [← pow_mul, Nat.mul_comm, Nat.eq_of_beq_eq_true product]
    exact ZMod.pow_card_sub_one_eq_one nonzero
  rcases one_or_minusOne _ s fermat with one | ⟨i, hi, minus⟩
  · apply Nat.ne_of_beq_eq_false first
    have cast : ((b ^ d : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
      rw [Nat.cast_pow, one, Nat.cast_one]
    rw [powMod_def, (ZMod.natCast_eq_natCast_iff' _ _ n).mp cast,
      Nat.mod_eq_of_lt (show 1 < n by omega)]
  · apply avoidsMinusOne_spec rest i hi
    have cast : ((b ^ (2 ^ i * d) : ℕ) : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_pow, Nat.mul_comm, pow_mul, minus,
        Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one,
        ZMod.natCast_self, zero_sub]
    rw [powMod_def, (ZMod.natCast_eq_natCast_iff' _ _ n).mp cast,
      Nat.mod_eq_of_lt (show n - 1 < n by omega)]
end Verin.Certificates.Primality
