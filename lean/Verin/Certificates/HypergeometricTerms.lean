module
public import Verin.Certificates.Recurrences
public import Verin.Certificates.Sparse

/-! Recurrences with polynomial coefficients, and solutions `m n * t n` with a
hypergeometric term `t`: `den n * t (n + 1) = num n * t n` (Petkovšek, Wilf, and
Zeilberger, A = B, 1996, chapter 8).

Divided by `t n`, and multiplied by the denominators, the recurrence for such a
sequence is one identity between polynomials in `n`. The kernel computes
it, parameters included: variable 0 is `n`, and the others are free. -/
@[expose] public section
namespace Verin.Certificates
namespace Sparse

/-- `p` at `x₀ + i` instead of `x₀`. -/
def translateFirst (i : ℤ) : Sparse → Sparse
  | [] => []
  | (c, []) :: p => plus [(c, [])] (translateFirst i p)
  | (c, e :: s) :: p =>
    plus (times (power [(1, [1]), (i, [])] e) [(c, 0 :: s)]) (translateFirst i p)

/-- The values with `a` for variable 0 and `w` for the others. -/
def atFirst {R : Type*} (w : ℕ → R) (a : R) : ℕ → R
  | 0 => a
  | j + 1 => w j

theorem value_translateFirst {R : Type*} [CommRing R] (w : ℕ → R) (a : R) (i : ℤ) :
    ∀ p : Sparse, value (atFirst w a) (translateFirst i p) = value (atFirst w (a + (i : R))) p
  | [] => by simp only [translateFirst, value]
  | (c, []) :: p => by
    simp only [translateFirst, value_plus, value, monomialValue, value_translateFirst w a i p,
      add_zero]
  | (c, e :: s) :: p => by
    have linear : value (atFirst w a) [(1, [1]), (i, [])] = a + (i : R) := by
      simp only [value, monomialValue, atFirst, Int.cast_one, one_mul, mul_one, pow_one, add_zero]
    simp only [translateFirst, value_plus, value_times, value_power, linear,
      value_translateFirst w a i p]
    simp only [value, monomialValue, atFirst, pow_zero, one_mul, add_zero]
    ring
end Sparse

namespace Recurrences
open Sparse

/-- `den (n + i) * … * den (n + i + length - 1)`. -/
def denominators (den : Sparse) : ℕ → ℕ → Sparse
  | _, 0 => one
  | i, length + 1 => times (translateFirst i den) (denominators den (i + 1) length)

/-- The recurrence from the coefficient number `i` on, divided by `t (n + i)`
and multiplied by the denominators. -/
def reduced (num den multiplier : Sparse) : ℕ → List Sparse → Sparse
  | _, [] => []
  | i, a :: coefficients =>
    plus (times (times a (translateFirst i multiplier)) (denominators den i coefficients.length))
      (times (translateFirst i num) (reduced num den multiplier (i + 1) coefficients))

/-- `multiplier * t` solves the recurrence with the coefficients, the one of
`y n` first. -/
def checkHypergeometric (num den multiplier : Sparse) (coefficients : List Sparse) : Bool :=
  isZero (reduced num den multiplier 0 coefficients)

section
variable {K : Type*} [Field K]

/-- `Σ aₖ(n) y(n + i + k)`. -/
def applied (w : ℕ → K) (y : ℕ → K) (n : ℕ) : ℕ → List Sparse → K
  | _, [] => 0
  | i, a :: coefficients =>
    value (atFirst w (n : K)) a * y (n + i) + applied w y n (i + 1) coefficients

theorem applied_eq (w : ℕ → K) (y : ℕ → K) (n : ℕ) : ∀ (coefficients : List Sparse) (i : ℕ),
    applied w y n i coefficients = ∑ k ∈ Finset.range coefficients.length,
      value (atFirst w (n : K)) (coefficients.getD k []) * y (n + i + k)
  | [], i => by simp only [applied, List.length_nil, Finset.sum_range_zero]
  | a :: coefficients, i => by
    rw [applied, applied_eq w y n coefficients (i + 1), List.length_cons, Finset.sum_range_succ',
      add_comm]
    have first : value (atFirst w (n : K)) ((a :: coefficients).getD 0 []) * y (n + i + 0) =
        value (atFirst w (n : K)) a * y (n + i) := by
      rw [List.getD_cons_zero, Nat.add_zero]
    rw [first]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have index : n + (i + 1) + k = n + i + (k + 1) := by omega
    rw [List.getD_cons_succ, index]

variable {num den multiplier : Sparse} {w : ℕ → K} {t : ℕ → K} {start : ℕ}

theorem value_translate (p : Sparse) (n i : ℕ) :
    value (atFirst w (n : K)) (translateFirst (i : ℤ) p) =
      value (atFirst w ((n + i : ℕ) : K)) p := by
  rw [value_translateFirst, Int.cast_natCast, Nat.cast_add]

/-- The sum is the reduced polynomial times the term, over the denominators. -/
theorem reduced_eq (step : ∀ n, start ≤ n →
      value (atFirst w (n : K)) den * t (n + 1) = value (atFirst w (n : K)) num * t n)
    {n : ℕ} (hn : start ≤ n) : ∀ (coefficients : List Sparse) (a : Sparse) (i : ℕ),
    t (n + i) * value (atFirst w (n : K)) (reduced num den multiplier i (a :: coefficients)) =
      value (atFirst w (n : K)) (denominators den i coefficients.length) *
        applied w (fun k => value (atFirst w (k : K)) multiplier * t k) n i (a :: coefficients)
  | [], a, i => by
    simp only [reduced, applied, List.length_nil, denominators, value_plus, value_times,
      value_translate, value_one, value]
    ring
  | b :: coefficients, a, i => by
    have later := reduced_eq step hn coefficients b (i + 1)
    have ratio := step (n + i) (by omega)
    have index : n + (i + 1) = n + i + 1 := by omega
    rw [index] at later
    rw [reduced, applied, List.length_cons, denominators]
    simp only [value_plus, value_times, value_translate]
    linear_combination
      value (atFirst w ((n + i : ℕ) : K)) den * later -
        value (atFirst w (n : K)) (reduced num den multiplier (i + 1) (b :: coefficients)) * ratio

theorem denominators_ne_zero (regular : ∀ n, start ≤ n → value (atFirst w (n : K)) den ≠ 0)
    {n : ℕ} (hn : start ≤ n) : ∀ length i : ℕ,
      value (atFirst w (n : K)) (denominators den i length) ≠ 0
  | 0, i => by
    rw [denominators, value_one]
    exact one_ne_zero
  | length + 1, i => by
    rw [denominators, value_times, value_translate]
    exact mul_ne_zero (regular (n + i) (by omega)) (denominators_ne_zero regular hn length (i + 1))

/-- **A hypergeometric solution of a recurrence**, from `start` on, where the
denominator of the ratio has no zero. `w` has the values of the parameters. -/
theorem hypergeometricSolution {order : ℕ} {coefficients : List Sparse}
    (h : checkHypergeometric num den multiplier coefficients = true)
    (length : coefficients.length = order + 1)
    (step : ∀ n, start ≤ n →
      value (atFirst w (n : K)) den * t (n + 1) = value (atFirst w (n : K)) num * t n)
    (regular : ∀ n, start ≤ n → value (atFirst w (n : K)) den ≠ 0) :
    Satisfies order start (fun i n => value (atFirst w (n : K)) (coefficients.getD i []))
      (fun _ => 0) (fun n => value (atFirst w (n : K)) multiplier * t n) := by
  intro n hn
  cases coefficients with
  | nil => exact absurd length (by simp)
  | cons a coefficients =>
    have e := reduced_eq (multiplier := multiplier) step hn coefficients a 0
    rw [value_isZero _ _ h, mul_zero] at e
    have zero := (mul_eq_zero.mp e.symm).resolve_left
      (denominators_ne_zero regular hn coefficients.length 0)
    rw [applied_eq, length, Nat.add_zero n] at zero
    exact zero
end
end Recurrences
end Verin.Certificates
