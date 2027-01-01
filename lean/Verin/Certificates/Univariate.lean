module
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! Polynomials in one variable as lists of integers, the constant term first.

For certificates that need degrees and values, where `Sparse` only has identities. -/
@[expose] public section
namespace Verin.Certificates

abbrev Univariate := List ℤ

namespace Univariate

def plus : Univariate → Univariate → Univariate
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: plus p q

def scale (c : ℤ) : Univariate → Univariate
  | [] => []
  | a :: p => c * a :: scale c p

/-- Multiplication by the variable, without a zero at the end for zero. -/
def shift : Univariate → Univariate
  | [] => []
  | a :: p => 0 :: a :: p

def times : Univariate → Univariate → Univariate
  | [], _ => []
  | a :: p, q => plus (scale a q) (shift (times p q))

def derivative : Univariate → Univariate
  | [] => []
  | _ :: p => plus p (shift (derivative p))

def isZero : Univariate → Bool
  | [] => true
  | a :: p => decide (a = 0) && isZero p

/-- Whether the last number is there and isn't zero: the degree can be read off. -/
def lastNonzero : Univariate → Bool
  | [] => false
  | [a] => !decide (a = 0)
  | _ :: b :: p => lastNonzero (b :: p)

/-- `p (x + c)`. -/
def translate (c : ℤ) : Univariate → Univariate
  | [] => []
  | a :: p => plus [a] (times [c, 1] (translate c p))

/-- `p (-x)`. -/
def negateVariable : Univariate → Univariate
  | [] => []
  | a :: p => a :: scale (-1) (negateVariable p)

/-- `b ^ n * p (a / b)` for a list of `n` numbers: an integer with the sign
of the value, when `b` is positive. -/
def scaledValue (a b : ℤ) : Univariate → ℤ
  | [] => 0
  | c :: p => c * b ^ (p.length + 1) + a * scaledValue a b p

section
open Polynomial
variable (A : Type*) [CommRing A]

noncomputable def polynomial : Univariate → A[X]
  | [] => 0
  | a :: p => C (a : A) + X * polynomial p

variable {A}

theorem polynomial_plus : ∀ p q : Univariate,
    polynomial A (plus p q) = polynomial A p + polynomial A q
  | [], q => by simp only [plus, polynomial, zero_add]
  | a :: p, [] => by simp only [plus, polynomial, add_zero]
  | a :: p, b :: q => by
    simp only [plus, polynomial, polynomial_plus p q, Int.cast_add, C_add]
    ring

theorem polynomial_scale (c : ℤ) : ∀ p : Univariate,
    polynomial A (scale c p) = C (c : A) * polynomial A p
  | [] => by simp only [scale, polynomial, mul_zero]
  | a :: p => by
    simp only [scale, polynomial, polynomial_scale c p, Int.cast_mul, C_mul]
    ring

theorem polynomial_shift : ∀ p : Univariate, polynomial A (shift p) = X * polynomial A p
  | [] => by simp only [shift, polynomial, mul_zero]
  | a :: p => by simp only [shift, polynomial, Int.cast_zero, C_0, zero_add]

theorem polynomial_times : ∀ p q : Univariate,
    polynomial A (times p q) = polynomial A p * polynomial A q
  | [], q => by simp only [times, polynomial, zero_mul]
  | a :: p, q => by
    simp only [times, polynomial, polynomial_plus, polynomial_scale, polynomial_shift,
      polynomial_times p q]
    ring

theorem polynomial_derivative : ∀ p : Univariate,
    polynomial A (derivative p) = Polynomial.derivative (polynomial A p)
  | [] => by simp only [derivative, polynomial, Polynomial.derivative_zero]
  | a :: p => by
    simp only [derivative, polynomial, polynomial_plus, polynomial_shift,
      polynomial_derivative p, derivative_add, derivative_C, derivative_mul, derivative_X]
    ring

theorem polynomial_isZero : ∀ p : Univariate, isZero p = true → polynomial A p = 0
  | [], _ => rfl
  | a :: p, h => by
    simp only [isZero, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [polynomial, h.1, polynomial_isZero p h.2, Int.cast_zero, C_0, mul_zero, add_zero]

theorem eval_cons (x : A) (a : ℤ) (p : Univariate) :
    (polynomial A (a :: p)).eval x = (a : A) + x * (polynomial A p).eval x := by
  simp only [polynomial, eval_add, eval_C, eval_mul, eval_X]

theorem eval_translate (c : ℤ) (x : A) : ∀ p : Univariate,
    (polynomial A (translate c p)).eval x = (polynomial A p).eval (x + (c : A))
  | [] => by simp only [translate, polynomial, eval_zero]
  | a :: p => by
    simp only [translate, polynomial_plus, polynomial_times, eval_add, eval_mul, eval_cons,
      eval_translate c x p]
    simp only [polynomial, eval_zero, Int.cast_one]
    ring

theorem eval_negateVariable (x : A) : ∀ p : Univariate,
    (polynomial A (negateVariable p)).eval x = (polynomial A p).eval (-x)
  | [] => by simp only [negateVariable, polynomial, eval_zero]
  | a :: p => by
    simp only [negateVariable, eval_cons, polynomial_scale, eval_mul, eval_C,
      eval_negateVariable x p,
      Int.cast_neg, Int.cast_one]
    ring

/-! ### Degrees -/

theorem coeff_polynomial : ∀ (p : Univariate) (i : ℕ),
    (polynomial A p).coeff i = ((p.getD i 0 : ℤ) : A)
  | [], i => by simp only [polynomial, coeff_zero, List.getD_nil, Int.cast_zero]
  | a :: p, 0 => by
    simp only [polynomial, coeff_add, coeff_C_zero, mul_coeff_zero, coeff_X_zero, zero_mul,
      add_zero, List.getD_cons_zero]
  | a :: p, i + 1 => by
    simp only [polynomial, coeff_add, coeff_C_succ, coeff_X_mul, zero_add, List.getD_cons_succ]
    exact coeff_polynomial p i

theorem degree_lt_length (p : Univariate) : (polynomial A p).degree < (p.length : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_polynomial, List.getD_eq_default _ _ hi, Int.cast_zero]

theorem last_ne_zero : ∀ p : Univariate, lastNonzero p = true →
    ∃ n, p.length = n + 1 ∧ p.getD n 0 ≠ 0
  | [], h => absurd h Bool.false_ne_true
  | [a], h => by
    simp only [lastNonzero, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact ⟨0, rfl, h⟩
  | _ :: b :: p, h => by
    obtain ⟨n, length, last⟩ := last_ne_zero (b :: p) h
    refine ⟨n + 1, ?_, ?_⟩
    · rw [List.length_cons, length]
    · rw [List.getD_cons_succ]
      exact last

theorem length_le_degree [CharZero A] {p : Univariate} {n : ℕ} (h : lastNonzero p = true)
    (le : n < p.length) : (n : WithBot ℕ) ≤ (polynomial A p).degree := by
  obtain ⟨m, length, last⟩ := last_ne_zero p h
  have top : (m : WithBot ℕ) ≤ (polynomial A p).degree := by
    apply le_degree_of_ne_zero
    rw [coeff_polynomial]
    exact Int.cast_ne_zero.mpr last
  have small : n ≤ m := by omega
  exact le_trans (by exact_mod_cast small) top

theorem polynomial_ne_zero [CharZero A] {p : Univariate} (h : lastNonzero p = true) :
    polynomial A p ≠ 0 := by
  obtain ⟨m, _, last⟩ := last_ne_zero p h
  intro zero
  have c := coeff_polynomial (A := A) p m
  rw [zero, coeff_zero] at c
  exact Int.cast_ne_zero.mpr last c.symm

/-- A list shorter than one that ends in a nonzero number has a smaller degree. -/
theorem degree_lt_degree [CharZero A] {p q : Univariate} (shorter : p.length < q.length)
    (h : lastNonzero q = true) : (polynomial A p).degree < (polynomial A q).degree :=
  (degree_lt_length p).trans_le (length_le_degree h shorter)
end

section
open Polynomial
variable {K : Type*} [Field K]

theorem scaledValue_eq {a b : ℤ} (hb : (b : K) ≠ 0) : ∀ p : Univariate,
    (scaledValue a b p : K) =
      (b : K) ^ p.length * (polynomial K p).eval ((a : K) / (b : K))
  | [] => by simp only [scaledValue, polynomial, eval_zero, mul_zero, Int.cast_zero]
  | c :: p => by
    have cancel : (b : K) * ((a : K) / (b : K)) = (a : K) := by
      rw [mul_comm, div_mul_cancel₀ _ hb]
    simp only [scaledValue, eval_cons, List.length_cons, Int.cast_add, Int.cast_mul, Int.cast_pow,
      scaledValue_eq hb p]
    rw [pow_succ]
    linear_combination
      (-((b : K) ^ p.length * (polynomial K p).eval ((a : K) / (b : K)))) * cancel
end
end Univariate
end Verin.Certificates
