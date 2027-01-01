module
public import Verin.Certificates.Ideals
public import Mathlib.Algebra.Field.Basic

/-! Zeros of one polynomial at the common zeros of others, with one more
variable `t`: `d = Σ q * g + c * (1 - t * p)` (Rabinowitsch's trick). Where all `g` vanish,
`p ≠ 0` and `t = 1 / p` would make the right side zero.

The cofactors have `t` as variable 0 and the others after it; the
checker moves the variables of `p` and the `g` itself. -/
@[expose] public section
namespace Verin.Certificates
namespace Sparse

/-- Variable `i` becomes variable `i + 1`. -/
def shiftVariables : Sparse → Sparse
  | [] => []
  | (c, s) :: p => (c, 0 :: s) :: shiftVariables p

theorem value_shiftVariables {R : Type*} [CommRing R] (v : ℕ → R) : ∀ p : Sparse,
    value v (shiftVariables p) = value (fun i => v (i + 1)) p
  | [] => by simp only [shiftVariables, value]
  | (c, s) :: p => by
    simp only [shiftVariables, value, monomialValue, pow_zero, one_mul, value_shiftVariables v p]
end Sparse
open Sparse

/-- `1 - t * p`. -/
def inverseRelation (p : Sparse) : Sparse :=
  plus one (scale (-1) (times [(1, [1])] (shiftVariables p)))

def shiftRows : List (Sparse × Sparse) → List (Sparse × Sparse)
  | [] => []
  | (q, g) :: rows => (q, shiftVariables g) :: shiftRows rows

def checkVanishes (d : ℤ) (p c : Sparse) (rows : List (Sparse × Sparse)) : Bool :=
  checkMembership d one ((c, inverseRelation p) :: shiftRows rows)

section
variable {K : Type*} [Field K] [CharZero K]

/-- The value `a` for variable 0, and the values `v` after it. -/
def prepend (a : K) (v : ℕ → K) : ℕ → K
  | 0 => a
  | i + 1 => v i

omit [CharZero K] in
theorem shiftRows_zero {a : K} {v : ℕ → K} : ∀ rows : List (Sparse × Sparse),
    (∀ row ∈ rows, value v row.2 = 0) → ∀ row ∈ shiftRows rows, value (prepend a v) row.2 = 0
  | [], _, _, mem => absurd mem List.not_mem_nil
  | (q, g) :: rows, zeros, row, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · change value (prepend a v) (shiftVariables g) = 0
      rw [value_shiftVariables]
      exact zeros (q, g) List.mem_cons_self
    · exact shiftRows_zero rows (fun other m => zeros other (List.mem_cons_of_mem _ m)) row mem

/-- **`p` vanishes at every common zero**, in every field of characteristic zero. -/
theorem vanishesAtZeros {d : ℤ} {p c : Sparse} {rows : List (Sparse × Sparse)}
    (h : checkVanishes d p c rows = true) {v : ℕ → K}
    (zeros : ∀ row ∈ rows, value v row.2 = 0) : value v p = 0 := by
  by_contra nonzero
  refine noCommonZero (prepend (value v p)⁻¹ v) h ?_
  intro row mem
  rcases List.mem_cons.mp mem with rfl | mem
  · change value (prepend (value v p)⁻¹ v) (inverseRelation p) = 0
    have same : (fun i => prepend (value v p)⁻¹ v (i + 1)) = v := rfl
    have t : value (prepend (value v p)⁻¹ v) [(1, [1])] = (value v p)⁻¹ := by
      simp only [value, monomialValue, prepend, Int.cast_one, one_mul, mul_one, pow_one, add_zero]
    rw [inverseRelation, value_plus, value_scale, value_times, value_one, t,
      value_shiftVariables, same, inv_mul_cancel₀ nonzero, Int.cast_neg, Int.cast_one]
    ring
  · exact shiftRows_zero rows zeros row mem

/-- **An empty case**: the equations leave no point where a product of the
inequations is nonzero. -/
theorem emptyCase {d : ℤ} {p c : Sparse} {rows : List (Sparse × Sparse)}
    (h : checkVanishes d p c rows = true) :
    ¬ ∃ v : ℕ → K, (∀ row ∈ rows, value v row.2 = 0) ∧ value v p ≠ 0 :=
  fun ⟨_, zeros, nonzero⟩ => nonzero (vanishesAtZeros h zeros)
end
end Verin.Certificates
