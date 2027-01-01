module
public import Verin.Certificates.Sparse
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Linarith

/-! Polynomial inequalities by sums of squares.

A positive semidefinite rational Gram matrix `L D Lᵀ` is the identity
`d * p = Σ c * q ^ 2` with the entries `c` of `D`, which are nonnegative,
and the polynomials `q = Lᵀ * monomials`. With products of the given
inequalities as further factors, `d * p = Σ c * q ^ 2 * g`, this is the
certificate of Putinar's and Schmüdgen's Positivstellensatz. It proves the
inequality at every point, over every ordered field. That a certificate
exists is a matter of the search, and isn't claimed here. -/
@[expose] public section
namespace Verin.Certificates
open Sparse

/-- One summand `weight * root ^ 2 * factor`. -/
structure Square where
  weight : ℤ
  root : Sparse
  factor : Sparse

def sumOfSquares : List Square → Sparse
  | [] => []
  | s :: squares =>
    plus (scale s.weight (times (times s.root s.root) s.factor)) (sumOfSquares squares)

def weightsNonnegative : List Square → Bool
  | [] => true
  | s :: squares => decide (0 ≤ s.weight) && weightsNonnegative squares

/-- `d * p = Σ c * q ^ 2 * g` with `0 < d` and all `0 ≤ c`. -/
def checkSquares (d : ℤ) (p : Sparse) (squares : List Square) : Bool :=
  decide (0 < d) && weightsNonnegative squares && same (scale d p) (sumOfSquares squares)

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem sumOfSquares_nonneg (v : ℕ → K) : ∀ squares : List Square,
    weightsNonnegative squares = true → (∀ s ∈ squares, 0 ≤ value v s.factor) →
      0 ≤ value v (sumOfSquares squares)
  | [], _, _ => le_refl (0 : K)
  | s :: squares, h, factors => by
    simp only [weightsNonnegative, Bool.and_eq_true, decide_eq_true_eq] at h
    have weight : (0 : K) ≤ (s.weight : K) := by exact_mod_cast h.1
    have factor := factors s List.mem_cons_self
    have tail := sumOfSquares_nonneg v squares h.2
      (fun t mem => factors t (List.mem_cons_of_mem _ mem))
    simp only [sumOfSquares, value_plus, value_scale, value_times]
    exact add_nonneg (mul_nonneg weight (mul_nonneg (mul_self_nonneg _) factor)) tail

/-- **A weighted sum of squares is nonnegative** where its factors are. -/
theorem nonnegative {d : ℤ} {p : Sparse} {squares : List Square}
    (h : checkSquares d p squares = true) {v : ℕ → K}
    (factors : ∀ s ∈ squares, 0 ≤ value v s.factor) : 0 ≤ value v p := by
  simp only [checkSquares, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨positive, weights⟩, identity⟩ := h
  have pd : (0 : K) < (d : K) := by exact_mod_cast positive
  have sum := sumOfSquares_nonneg v squares weights factors
  rw [← value_same v identity, value_scale] at sum
  exact le_of_mul_le_mul_left (show (d : K) * 0 ≤ (d : K) * value v p by rwa [mul_zero]) pd

/-- Without factors other than one, the inequality holds everywhere. -/
theorem nonnegativeEverywhere {d : ℤ} {p : Sparse} {squares : List Square}
    (h : checkSquares d p squares = true) (plain : ∀ s ∈ squares, s.factor = one)
    (v : ℕ → K) : 0 ≤ value v p :=
  nonnegative h fun s mem => by
    rw [plain s mem, value_one]
    exact zero_le_one

/-- **A multiplier**: nonnegative polynomials need not be sums of squares
of polynomials, but `m * p` can be one with a positive `m` (Artin's
solution of Hilbert's seventeenth problem). -/
theorem nonnegativeWithMultiplier {d : ℤ} {m p : Sparse} {squares : List Square}
    (h : checkSquares d (times m p) squares = true) {v : ℕ → K}
    (factors : ∀ s ∈ squares, 0 ≤ value v s.factor) (positive : 0 < value v m) :
    0 ≤ value v p := by
  have n := nonnegative h factors
  rw [value_times] at n
  exact le_of_mul_le_mul_left (by rwa [mul_zero]) positive

/-- A lower bound: `d * p = bound + Σ c * q ^ 2 * g`. -/
theorem lowerBound {d bound : ℤ} {p : Sparse} {squares : List Square}
    (h : checkSquares d (plus p (scale (-bound) one)) squares = true) {v : ℕ → K}
    (factors : ∀ s ∈ squares, 0 ≤ value v s.factor) : (bound : K) ≤ value v p := by
  have n := nonnegative h factors
  rw [value_plus, value_scale, value_one, Int.cast_neg] at n
  linarith

/-- A rational lower bound `bound / e`, by the same identity for `e * p`. -/
theorem rationalLowerBound {d bound e : ℤ} (positive : 0 < e) {p : Sparse}
    {squares : List Square}
    (h : checkSquares d (plus (scale e p) (scale (-bound) one)) squares = true) {v : ℕ → K}
    (factors : ∀ s ∈ squares, 0 ≤ value v s.factor) : (bound : K) / (e : K) ≤ value v p := by
  have pe : (0 : K) < (e : K) := by exact_mod_cast positive
  have n := lowerBound h factors
  rw [value_scale] at n
  rw [div_le_iff₀ pe, mul_comm]
  exact n

/-- **Infeasibility**: a negative number is a sum of squares with the given
polynomials as factors, so they can't all be nonnegative. -/
theorem notAllNonnegative {d : ℤ} {squares : List Square}
    (h : checkSquares d [(-1, [])] squares = true) (v : ℕ → K) :
    ¬ ∀ s ∈ squares, 0 ≤ value v s.factor := by
  intro factors
  have n := nonnegative h factors
  simp only [value, monomialValue, Int.cast_neg, Int.cast_one, mul_one, add_zero] at n
  linarith [zero_lt_one (α := K)]

/-- **The sharp bound**: with a point where the value is reached. -/
theorem sharpLowerBound {d bound : ℤ} {p : Sparse} {squares : List Square}
    (h : checkSquares d (plus p (scale (-bound) one)) squares = true) (region : Set (ℕ → K))
    (factors : ∀ v ∈ region, ∀ s ∈ squares, 0 ≤ value v s.factor)
    {w : ℕ → K} (inside : w ∈ region) (reached : value w p = (bound : K)) :
    IsLeast ((fun v => value v p) '' region) (bound : K) := by
  refine ⟨⟨w, inside, reached⟩, ?_⟩
  rintro x ⟨v, hv, rfl⟩
  exact lowerBound h (factors v hv)
end

/-! ### Quadratic forms -/

section
open Matrix
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem quadraticForm_eq (L : Matrix n m K) (D : m → K) (x : n → K) :
    x ⬝ᵥ ((L * diagonal D * Lᵀ) *ᵥ x) = ∑ i, D i * (Lᵀ *ᵥ x) i ^ 2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `A = L D Lᵀ` with a nonnegative diagonal `D`: the form is nonnegative. -/
theorem positiveSemidefinite {A : Matrix n n K} {L : Matrix n m K} {D : m → K}
    (identity : A = L * diagonal D * Lᵀ) (weights : ∀ i, 0 ≤ D i) (x : n → K) :
    0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  rw [identity, quadraticForm_eq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (weights i) (sq_nonneg _)

/-- With a positive diagonal, and an inverse of `L`, it is definite. -/
theorem positiveDefinite {A : Matrix n n K} {L : Matrix n m K} {M : Matrix m n K} {D : m → K}
    [DecidableEq n] (identity : A = L * diagonal D * Lᵀ) (inverse : L * M = 1)
    (weights : ∀ i, 0 < D i) {x : n → K} (nonzero : x ≠ 0) : 0 < x ⬝ᵥ (A *ᵥ x) := by
  rw [identity, quadraticForm_eq]
  have coordinate : ∃ i, (Lᵀ *ᵥ x) i ≠ 0 := by
    by_contra all
    push Not at all
    apply nonzero
    have zero : Lᵀ *ᵥ x = 0 := funext all
    have back : Mᵀ *ᵥ (Lᵀ *ᵥ x) = x := by
      rw [mulVec_mulVec, ← transpose_mul, inverse, transpose_one, one_mulVec]
    rw [← back, zero, mulVec_zero]
  obtain ⟨i, hi⟩ := coordinate
  refine Finset.sum_pos' (fun j _ => mul_nonneg (weights j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ i, ?_⟩
  exact mul_pos (weights i) (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hi).symm)
end
end Verin.Certificates
