module
public import Mathlib.Data.Nat.Factors
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Primality.Lucas

/-! The theorem of Pocklington: a number is prime when a part `F` of `p - 1` is
factored, `p < (F + 1) ^ 2`, and each prime factor of `F` has a witness. Modular
powers are Mathlib's `powMod`, made for the kernel. `PrimalityByCubes` has the test
for a smaller `F`, and `PrimalityChains` puts proofs together.

The third kind of certificate, a point on an elliptic curve (Goldwasser and
Kilian), rests on Hasse's bound, which Mathlib doesn't have. -/
@[expose] public section
namespace Verin.Certificates.Primality
open Mathlib.Tactic.Primality

/-- `prime ^ (exponent + 1) * cofactor = p - 1`, with a witness for the prime. -/
structure Factor where
  prime : ℕ
  exponent : ℕ
  cofactor : ℕ
  witness : ℕ

def Factor.power (f : Factor) : ℕ := f.prime ^ (f.exponent + 1)

/-- The factored part of `p - 1`. -/
def factoredPart : List Factor → ℕ
  | [] => 1
  | f :: factors => f.power * factoredPart factors

/-- `a ^ (p - 1) = 1` modulo `p`, and `a ^ ((p - 1) / q) - 1` has no factor in
common with `p`. -/
def checkFactor (p : ℕ) (f : Factor) : Bool :=
  Nat.beq (f.power * f.cofactor) (p - 1) &&
    Nat.beq (powMod f.witness (p - 1) p) 1 &&
    Nat.beq (Nat.gcd (powMod f.witness (f.cofactor * f.prime ^ f.exponent) p - 1) p) 1

def checkFactors (p : ℕ) : List Factor → Bool
  | [] => true
  | f :: factors => checkFactor p f && Nat.beq (Nat.gcd f.power (factoredPart factors)) 1 &&
      checkFactors p factors

def checkPocklington (p : ℕ) (factors : List Factor) : Bool :=
  Nat.blt 1 p && checkFactors p factors &&
    Nat.blt p ((factoredPart factors + 1) ^ 2)

/-- The heart of Pocklington's theorem: modulo a prime factor `r` of `p`, a
power of the witness has order `q ^ (n + 1)`. -/
theorem power_dvd {p q n m a r : ℕ} (hq : q.Prime) (hr : r.Prime) (rp : r ∣ p)
    (product : q ^ (n + 1) * m = p - 1) (one : powMod a (p - 1) p = 1)
    (coprime : Nat.gcd (powMod a (m * q ^ n) p - 1) p = 1) : q ^ (n + 1) ∣ r - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  have reduce (e : ℕ) : ((powMod a e p : ℕ) : ZMod r) = (a : ZMod r) ^ e := by
    have same : ((a ^ e % p : ℕ) : ZMod r) = ((a ^ e : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff _ _ r).mpr ((Nat.mod_modEq _ _).of_dvd rp)
    rw [powMod_def, same, Nat.cast_pow]
  have full : ((a : ZMod r) ^ m) ^ q ^ (n + 1) = 1 := by
    rw [← pow_mul, mul_comm m, product, ← reduce, one, Nat.cast_one]
  have proper : ¬((a : ZMod r) ^ m) ^ q ^ n = 1 := by
    intro h
    rw [← pow_mul, ← reduce] at h
    have congruent : powMod a (m * q ^ n) p ≡ 1 [MOD r] :=
      (ZMod.natCast_eq_natCast_iff _ _ r).mp (by rw [h, Nat.cast_one])
    have d : r ∣ powMod a (m * q ^ n) p - 1 := by
      rcases Nat.eq_zero_or_pos (powMod a (m * q ^ n) p) with zero | positive
      · rw [zero]
        exact dvd_zero r
      · exact (Nat.modEq_iff_dvd' positive).mp congruent.symm
    have bad := Nat.dvd_gcd d rp
    rw [coprime] at bad
    exact hr.one_lt.ne' (Nat.dvd_one.mp bad)
  have order : orderOf ((a : ZMod r) ^ m) = q ^ (n + 1) := orderOf_eq_prime_pow proper full
  have nonzero : (a : ZMod r) ^ m ≠ 0 := by
    intro zero
    rw [zero, zero_pow (pow_ne_zero _ hq.ne_zero)] at full
    exact zero_ne_one full
  rw [← order]
  exact ZMod.orderOf_dvd_card_sub_one nonzero

theorem factoredPart_dvd {p r : ℕ} (hr : r.Prime) (rp : r ∣ p) : ∀ factors : List Factor,
    (∀ f ∈ factors, f.prime.Prime) → checkFactors p factors = true →
      factoredPart factors ∣ r - 1
  | [], _, _ => one_dvd _
  | f :: factors, primes, h => by
    simp only [checkFactors, checkFactor, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨product, one⟩, coprime⟩, disjoint⟩, rest⟩ := h
    have first : f.power ∣ r - 1 :=
      power_dvd (q := f.prime) (n := f.exponent) (m := f.cofactor) (a := f.witness)
        (primes f List.mem_cons_self) hr rp (Nat.eq_of_beq_eq_true product)
        (Nat.eq_of_beq_eq_true one) (Nat.eq_of_beq_eq_true coprime)
    have others := factoredPart_dvd hr rp factors
      (fun g mem => primes g (List.mem_cons_of_mem _ mem)) rest
    have c : Nat.Coprime f.power (factoredPart factors) := Nat.eq_of_beq_eq_true disjoint
    exact c.mul_dvd_of_dvd_of_dvd first others

/-- **Pocklington's theorem**: every prime factor of `p` is 1 modulo the
factored part `F` of `p - 1`, so none is as small as the square root of `p`. -/
theorem prime_of_checkPocklington {p : ℕ} {factors : List Factor}
    (primes : ∀ f ∈ factors, f.prime.Prime) (h : checkPocklington p factors = true) :
    p.Prime := by
  simp only [checkPocklington, Bool.and_eq_true] at h
  obtain ⟨⟨large, checked⟩, bound⟩ := h
  have hp : 1 < p := Nat.le_of_ble_eq_true large
  have square : p < (factoredPart factors + 1) ^ 2 := Nat.le_of_ble_eq_true bound
  by_contra composite
  have hr : p.minFac.Prime := Nat.minFac_prime hp.ne'
  have small : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) composite
  have d := factoredPart_dvd hr (Nat.minFac_dvd p) factors primes checked
  have two := hr.two_le
  have le : factoredPart factors ≤ p.minFac - 1 := Nat.le_of_dvd (by omega) d
  have up : (factoredPart factors + 1) ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact absurd (square.trans_le (up.trans small)) (lt_irrefl p)
end Verin.Certificates.Primality
