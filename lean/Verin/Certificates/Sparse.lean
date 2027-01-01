module
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! Polynomials as lists of terms, for identities that the kernel computes.

A certificate's identity is multiplied by its common denominator, so that
all coefficients are integers: the kernel computes with them directly, and
compares no rational numbers. `Sparse.value` gives a list its meaning in any
commutative ring: with the values of the variables in a field it is the
number, and with the indeterminates of a polynomial ring it is the
polynomial.

Nothing is assumed about the lists. Terms in decreasing lexicographic order
make the operations fast, but a list out of order, or with repeated terms,
has a value all the same. A check can then fail for a true identity; it
can't succeed for a false one. -/
@[expose] public section
namespace Verin.Certificates

/-- A sum of terms: a coefficient, and the exponents of the variables
0, 1, 2, and so on. Exponents left out at the end are zero. -/
abbrev Sparse := List (ℤ × List ℕ)

namespace Sparse

def allZero : List ℕ → Bool
  | [] => true
  | a :: s => Nat.beq a 0 && allZero s

def sameExponents : List ℕ → List ℕ → Bool
  | [], t => allZero t
  | a :: s, [] => Nat.beq a 0 && allZero s
  | a :: s, b :: t => Nat.beq a b && sameExponents s t

/-- The order of the terms. Only speed depends on it. -/
def precedes : List ℕ → List ℕ → Bool
  | [], _ => false
  | _ :: _, [] => true
  | a :: s, b :: t => if Nat.beq a b then precedes s t else Nat.blt b a

def addExponents : List ℕ → List ℕ → List ℕ
  | [], t => t
  | a :: s, [] => a :: s
  | a :: s, b :: t => (a + b) :: addExponents s t

/-- Put a term into a sorted list, and continue with the tail from there.
Passing the rest of the first list as a function makes the merge of two
lists structurally recursive. -/
def mergeTerm (c : ℤ) (s : List ℕ) (rest : Sparse → Sparse) : Sparse → Sparse
  | [] => (c, s) :: rest []
  | (d, t) :: q =>
    if sameExponents s t = true then
      if c + d = 0 then rest q else (c + d, s) :: rest q
    else if precedes s t = true then (c, s) :: rest ((d, t) :: q)
    else (d, t) :: mergeTerm c s rest q

def plus : Sparse → Sparse → Sparse
  | [] => fun q => q
  | (c, s) :: p => mergeTerm c s (plus p)

def timesTerm (c : ℤ) (s : List ℕ) : Sparse → Sparse
  | [] => []
  | (d, t) :: p => (c * d, addExponents s t) :: timesTerm c s p

def times : Sparse → Sparse → Sparse
  | [], _ => []
  | (c, s) :: p, q => plus (timesTerm c s q) (times p q)

def scale (c : ℤ) (p : Sparse) : Sparse := timesTerm c [] p

def one : Sparse := [(1, [])]

def power (p : Sparse) : ℕ → Sparse
  | 0 => one
  | n + 1 => times p (power p n)

/-- `Σ q * g` over the pairs `(q, g)`. -/
def combination : List (Sparse × Sparse) → Sparse
  | [] => []
  | (q, g) :: rows => plus (times q g) (combination rows)

def isZero : Sparse → Bool
  | [] => true
  | (c, _) :: p => decide (c = 0) && isZero p

def same (p q : Sparse) : Bool := isZero (plus p (scale (-1) q))

section Value
variable {R : Type*} [CommRing R]

def monomialValue : List ℕ → (ℕ → R) → R
  | [], _ => 1
  | e :: s, v => v 0 ^ e * monomialValue s (fun i => v (i + 1))

/-- The value where variable `i` is `v i`. -/
def value (v : ℕ → R) : Sparse → R
  | [] => 0
  | (c, s) :: p => (c : R) * monomialValue s v + value v p

theorem monomialValue_allZero : ∀ (s : List ℕ) (v : ℕ → R), allZero s = true →
    monomialValue s v = 1
  | [], _, _ => rfl
  | a :: s, v, h => by
    simp only [allZero, Bool.and_eq_true] at h
    have a0 : a = 0 := Nat.eq_of_beq_eq_true h.1
    simp only [monomialValue, a0, pow_zero, one_mul]
    exact monomialValue_allZero s _ h.2

theorem monomialValue_same : ∀ (s t : List ℕ) (v : ℕ → R), sameExponents s t = true →
    monomialValue s v = monomialValue t v
  | [], t, v, h => (monomialValue_allZero t v h).symm
  | a :: s, [], v, h => monomialValue_allZero (a :: s) v h
  | a :: s, b :: t, v, h => by
    simp only [sameExponents, Bool.and_eq_true] at h
    have ab : a = b := Nat.eq_of_beq_eq_true h.1
    simp only [monomialValue, ab]
    rw [monomialValue_same s t _ h.2]

theorem monomialValue_add : ∀ (s t : List ℕ) (v : ℕ → R),
    monomialValue (addExponents s t) v = monomialValue s v * monomialValue t v
  | [], t, v => by simp only [addExponents, monomialValue, one_mul]
  | a :: s, [], v => by simp only [addExponents, monomialValue, mul_one]
  | a :: s, b :: t, v => by
    simp only [addExponents, monomialValue, monomialValue_add s t, pow_add]
    ring

variable (v : ℕ → R)

theorem value_mergeTerm (c : ℤ) (s : List ℕ) (rest : Sparse → Sparse) (r : R)
    (h : ∀ q, value v (rest q) = r + value v q) :
    ∀ q, value v (mergeTerm c s rest q) = (c : R) * monomialValue s v + r + value v q
  | [] => by
    simp only [mergeTerm, value, h]
    ring
  | (d, t) :: q => by
    have ih := value_mergeTerm c s rest r h q
    simp only [mergeTerm]
    split
    · rename_i equal
      have e := monomialValue_same s t v equal
      split
      · rename_i zero
        have z : (c : R) + (d : R) = 0 := by
          rw [← Int.cast_add, zero, Int.cast_zero]
        simp only [value, h, ← e]
        linear_combination (-(monomialValue s v)) * z
      · simp only [value, h, ← e, Int.cast_add]
        ring
    · split
      · simp only [value, h]
        ring
      · simp only [value, ih]
        ring

theorem value_plus : ∀ p q, value v (plus p q) = value v p + value v q
  | [], q => by simp only [plus, value, zero_add]
  | (c, s) :: p, q => by
    have h := value_mergeTerm v c s (plus p) (value v p) (value_plus p) q
    simp only [plus, value]
    exact h

theorem value_timesTerm (c : ℤ) (s : List ℕ) :
    ∀ p, value v (timesTerm c s p) = (c : R) * monomialValue s v * value v p
  | [] => by simp only [timesTerm, value, mul_zero]
  | (d, t) :: p => by
    simp only [timesTerm, value, monomialValue_add, value_timesTerm c s p, Int.cast_mul]
    ring

theorem value_times : ∀ p q, value v (times p q) = value v p * value v q
  | [], q => by simp only [times, value, zero_mul]
  | (c, s) :: p, q => by
    simp only [times, value, value_plus, value_timesTerm, value_times p q]
    ring

theorem value_scale (c : ℤ) (p : Sparse) : value v (scale c p) = (c : R) * value v p := by
  simp only [scale, value_timesTerm, monomialValue, mul_one]

theorem value_one : value v one = 1 := by
  simp only [one, value, monomialValue, Int.cast_one, mul_one, add_zero]

theorem value_power (p : Sparse) : ∀ n, value v (power p n) = value v p ^ n
  | 0 => by simp only [power, value_one, pow_zero]
  | n + 1 => by rw [power, value_times, value_power p n, pow_succ']

theorem value_combination : ∀ rows, value v (combination rows) =
    (rows.map fun row => value v row.1 * value v row.2).sum
  | [] => by simp only [combination, value, List.map_nil, List.sum_nil]
  | (q, g) :: rows => by
    simp only [combination, value_plus, value_times, value_combination rows, List.map_cons,
      List.sum_cons]

theorem value_isZero : ∀ p, isZero p = true → value v p = 0
  | [], _ => rfl
  | (c, s) :: p, h => by
    simp only [isZero, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [value, h.1, Int.cast_zero, zero_mul, zero_add]
    exact value_isZero p h.2

/-- Two lists that the check calls the same have the same value in every
commutative ring, whatever the variables are. -/
theorem value_same {p q : Sparse} (h : same p q = true) : value v p = value v q := by
  have e := value_isZero v _ h
  rw [value_plus, value_scale, Int.cast_neg, Int.cast_one] at e
  linear_combination e

theorem map_monomialValue {S : Type*} [CommRing S] (f : R →+* S) : ∀ (s : List ℕ) (v : ℕ → R),
    f (monomialValue s v) = monomialValue s (fun i => f (v i))
  | [], _ => by simp only [monomialValue, map_one]
  | e :: s, v => by
    simp only [monomialValue, map_mul, map_pow]
    rw [map_monomialValue f s]

/-- Evaluating the polynomial gives the number. -/
theorem map_value {S : Type*} [CommRing S] (f : R →+* S) : ∀ p : Sparse,
    f (value v p) = value (fun i => f (v i)) p
  | [] => by simp only [value, map_zero]
  | (c, s) :: p => by
    simp only [value, map_add, map_mul, map_intCast, map_monomialValue, map_value f p]

end Value
end Sparse
end Verin.Certificates
