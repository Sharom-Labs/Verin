module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UniformSpace.Matrix
public import Mathlib.Tactic.LinearCombination

/-! Similarity with an explicit inverse, and the matrix exponential.

`A P = P J` and `P Q = 1` are two products of matrices, without a division. Powers,
polynomials, and the exponential of `A` follow from those of `J`.
For the exponential there is also a direct certificate, whatever way it was
found: `E' = A E` with `E 0 = 1` has only the solution `exp (t A)`. -/
@[expose] public section
namespace Verin.Certificates.Matrices
open Matrix

/-! ### Products of integer matrices in the kernel -/

abbrev Rows := List (List ℤ)

def entry (m : Rows) (i j : ℕ) : ℤ := (m.getD i []).getD j 0

def sumBelow (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumBelow f n + f n

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

def productEntry (n : ℕ) (a b : Rows) (i j : ℕ) : ℤ :=
  sumBelow (fun k => entry a i k * entry b k j) n

/-- `x * (a * b) = y * (c * d)` for matrices of size `n`. -/
def checkProducts (n : ℕ) (x : ℤ) (a b : Rows) (y : ℤ) (c d : Rows) : Bool :=
  allBelow (fun i => allBelow (fun j =>
    decide (x * productEntry n a b i j = y * productEntry n c d i j)) n) n

/-- `a * b = x * 1`. -/
def checkInverse (n : ℕ) (a b : Rows) (x : ℤ) : Bool :=
  allBelow (fun i => allBelow (fun j =>
    decide (productEntry n a b i j = if Nat.beq i j = true then x else 0)) n) n

theorem allBelow_spec {f : ℕ → Bool} : ∀ {n : ℕ}, allBelow f n = true → ∀ i < n, f i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with less | equal
    · exact allBelow_spec h.2 i less
    · rw [equal]
      exact h.1

theorem sumBelow_eq (f : ℕ → ℤ) : ∀ n, sumBelow f n = ∑ k ∈ Finset.range n, f k
  | 0 => by rw [sumBelow, Finset.sum_range_zero]
  | n + 1 => by rw [sumBelow, sumBelow_eq f n, Finset.sum_range_succ]

section
variable {K : Type*} [Field K]

/-- The matrix with the given numerators and a common denominator. -/
def matrix (n : ℕ) (m : Rows) (denominator : ℤ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => (entry m i j : K) / (denominator : K)

theorem matrix_mul (n : ℕ) (a b : Rows) (x y : ℤ) (i j : Fin n) :
    (matrix n a x * matrix n b y : Matrix (Fin n) (Fin n) K) i j =
      (productEntry n a b i j : K) / ((x : K) * (y : K)) := by
  have terms : ∀ k : Fin n, (matrix n a x : Matrix (Fin n) (Fin n) K) i k * matrix n b y k j =
      (fun k : ℕ => ((entry a i k * entry b k j : ℤ) : K) / ((x : K) * (y : K))) (k : ℕ) := by
    intro k
    simp only [matrix, Matrix.of_apply, Int.cast_mul]
    exact div_mul_div_comm _ _ _ _
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun k _ => terms k,
    Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      ((entry a i k * entry b k j : ℤ) : K) / ((x : K) * (y : K))) n,
    ← Finset.sum_div, productEntry, sumBelow_eq, Int.cast_sum]

variable [CharZero K]

/-- `A * P = P * J`, from the numerators and the denominators `α`, `π`, `ι`. -/
theorem intertwines {n : ℕ} {a p j : Rows} {α π ι : ℤ} (hα : α ≠ 0) (hπ : π ≠ 0) (hι : ι ≠ 0)
    (h : checkProducts n ι a p α p j = true) :
    (matrix n a α * matrix n p π : Matrix (Fin n) (Fin n) K) = matrix n p π * matrix n j ι := by
  ext i k
  rw [matrix_mul, matrix_mul]
  have e : ι * productEntry n a p i k = α * productEntry n p j i k :=
    of_decide_eq_true (allBelow_spec (allBelow_spec h i i.isLt) k k.isLt)
  have e' : (ι : K) * (productEntry n a p i k : K) = (α : K) * (productEntry n p j i k : K) := by
    exact_mod_cast e
  have a0 : (α : K) ≠ 0 := Int.cast_ne_zero.mpr hα
  have p0 : (π : K) ≠ 0 := Int.cast_ne_zero.mpr hπ
  have i0 : (ι : K) ≠ 0 := Int.cast_ne_zero.mpr hι
  rw [div_eq_div_iff (mul_ne_zero a0 p0) (mul_ne_zero p0 i0)]
  linear_combination (π : K) * e'

/-- `P * Q = 1`, from the numerators and the denominators `π`, `κ`. -/
theorem inverse {n : ℕ} {p q : Rows} {π κ : ℤ} (hπ : π ≠ 0) (hκ : κ ≠ 0)
    (h : checkInverse n p q (π * κ) = true) :
    (matrix n p π * matrix n q κ : Matrix (Fin n) (Fin n) K) = 1 := by
  ext i k
  rw [matrix_mul, Matrix.one_apply]
  have e : productEntry n p q i k = if Nat.beq i k = true then π * κ else 0 :=
    of_decide_eq_true (allBelow_spec (allBelow_spec h i i.isLt) k k.isLt)
  have nonzero : (π : K) * (κ : K) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hπ) (Int.cast_ne_zero.mpr hκ)
  by_cases equal : i = k
  · subst equal
    have same : Nat.beq (i : ℕ) (i : ℕ) = true := Nat.beq_refl _
    rw [ite_eq_left same] at e
    rw [ite_eq_left (rfl : i = i), e, Int.cast_mul, div_self nonzero]
  · have different : ¬Nat.beq (i : ℕ) (k : ℕ) = true := fun same =>
      equal (Fin.ext (Nat.eq_of_beq_eq_true same))
    rw [ite_eq_right different] at e
    rw [ite_eq_right equal, e, Int.cast_zero, zero_div]
end

/-! ### What similarity gives -/

section
variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] {A J P Q : Matrix n n R}

theorem similar (intertwine : A * P = P * J) (inverse : P * Q = 1) : A = P * J * Q := by
  rw [← intertwine, mul_assoc, inverse, mul_one]

theorem similar_pow (intertwine : A * P = P * J) (inverse : P * Q = 1) (k : ℕ) :
    A ^ k = P * J ^ k * Q := by
  have step : ∀ k : ℕ, A ^ k * P = P * J ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, one_mul, mul_one]
    | succ k ih => rw [pow_succ, mul_assoc, intertwine, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  rw [← step k, mul_assoc, inverse, mul_one]

/-- `P` is a unit: the inverse is two-sided for square matrices. -/
def unit (inverse : P * Q = 1) : (Matrix n n R)ˣ := ⟨P, Q, inverse, mul_eq_one_comm.mp inverse⟩

/-- The characteristic polynomial is that of `J`; a triangular `J` has it
on the diagonal. -/
theorem similar_charpoly (intertwine : A * P = P * J) (inverse : P * Q = 1) :
    A.charpoly = J.charpoly := by
  rw [similar intertwine inverse, Matrix.charpoly_mul_comm, ← mul_assoc,
    mul_eq_one_comm.mp inverse, one_mul]
end

/-! ### The exponential -/

section
variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n]
  {A J P Q : Matrix n n 𝕂}

/-- **The exponential by similarity.** -/
theorem exp_similar (intertwine : A * P = P * J) (inverse : P * Q = 1) (t : 𝕂) :
    NormedSpace.exp (t • A) = P * NormedSpace.exp (t • J) * Q := by
  have scaled : t • A = (unit inverse : Matrix n n 𝕂) * (t • J) *
      ((unit inverse)⁻¹ : (Matrix n n 𝕂)ˣ) := by
    change t • A = P * (t • J) * Q
    rw [similar intertwine inverse, Matrix.mul_smul, Matrix.smul_mul]
  rw [scaled, Matrix.exp_units_conj]
  rfl

-- The topology of the norm in the proof is that of the statement only after
-- unfolding instances, as for the exponential in Mathlib.
set_option backward.isDefEq.respectTransparency false in
/-- An entry of `exp (t A)` has the corresponding entry of `exp (t A) A` as
its derivative. No norm on matrices is in the statement. -/
theorem hasDerivAt_exp_entry (A : Matrix n n 𝕂) (t : 𝕂) (i j : n) :
    HasDerivAt (fun u : 𝕂 => (NormedSpace.exp (u • A) : Matrix n n 𝕂) i j)
      ((NormedSpace.exp (t • A) * A) i j) t := by
  open scoped Matrix.Norms.Operator in
  have h : HasDerivAt (fun u : 𝕂 => NormedSpace.exp (u • A)) (NormedSpace.exp (t • A) * A) t :=
    hasDerivAt_exp_smul_const A t
  open scoped Matrix.Norms.Operator in
  let entry : Matrix n n 𝕂 →L[𝕂] 𝕂 :=
    { Matrix.entryLinearMap 𝕂 𝕂 i j with
      cont := Continuous.matrix_elem continuous_id i j }
  open scoped Matrix.Norms.Operator in
  exact entry.hasFDerivAt.comp_hasDerivAt t h

/-- **The exponential by its differential equation**: `E' = A E` entry by
entry and `E 0 = 1`. This covers every closed form, by Jordan blocks or by
spectral components, with the derivative of each entry as the certificate. -/
theorem exp_unique {E : 𝕂 → Matrix n n 𝕂}
    (equation : ∀ t i j, HasDerivAt (fun u => E u i j) ((A * E t) i j) t) (start : E 0 = 1)
    (t : 𝕂) : E t = NormedSpace.exp (t • A) := by
  have derivative (i j : n) (s : 𝕂) :
      HasDerivAt (fun u => (NormedSpace.exp (u • -A) * E u) i j) 0 s := by
    have sum : HasDerivAt (fun u => ∑ k, (NormedSpace.exp (u • -A) : Matrix n n 𝕂) i k * E u k j)
        (∑ k, ((NormedSpace.exp (s • -A) * -A) i k * E s k j +
          (NormedSpace.exp (s • -A) : Matrix n n 𝕂) i k * (A * E s) k j)) s :=
      HasDerivAt.fun_sum fun k _ => (hasDerivAt_exp_entry (-A) s i k).fun_mul (equation s k j)
    have zero : ∑ k, ((NormedSpace.exp (s • -A) * -A) i k * E s k j +
        (NormedSpace.exp (s • -A) : Matrix n n 𝕂) i k * (A * E s) k j) = 0 := by
      rw [Finset.sum_add_distrib, ← Matrix.mul_apply, ← Matrix.mul_apply, ← Matrix.add_apply]
      have cancel : NormedSpace.exp (s • -A) * -A * E s + NormedSpace.exp (s • -A) * (A * E s) =
          0 := by rw [mul_neg, neg_mul, mul_assoc, neg_add_cancel]
      rw [cancel, Matrix.zero_apply]
    rw [zero] at sum
    have same : (fun u => (NormedSpace.exp (u • -A) * E u) i j) =
        fun u => ∑ k, (NormedSpace.exp (u • -A) : Matrix n n 𝕂) i k * E u k j :=
      funext fun u => Matrix.mul_apply
    rw [same]
    exact sum
  have constant : NormedSpace.exp (t • -A) * E t = 1 := by
    ext i j
    have same : (NormedSpace.exp (t • -A) * E t) i j =
        (NormedSpace.exp ((0 : 𝕂) • -A) * E 0) i j := is_const_of_deriv_eq_zero (𝕜 := 𝕂)
      (f := fun s => (NormedSpace.exp (s • -A) * E s) i j)
      (fun s => (derivative i j s).differentiableAt) (fun s => (derivative i j s).deriv) t 0
    rw [same, start, zero_smul, NormedSpace.exp_zero, one_mul]
  have inverse : NormedSpace.exp (t • A) * NormedSpace.exp (t • -A) = 1 := by
    have commute : Commute (t • A) (t • -A) := by
      rw [smul_neg]
      exact (Commute.refl (t • A)).neg_right
    rw [← Matrix.exp_add_of_commute _ _ commute, smul_neg, add_neg_cancel, NormedSpace.exp_zero]
  calc E t = NormedSpace.exp (t • A) * NormedSpace.exp (t • -A) * E t := by rw [inverse, one_mul]
    _ = NormedSpace.exp (t • A) := by rw [mul_assoc, constant, mul_one]

/-- The series of a nilpotent matrix ends. -/
theorem exp_nilpotent {N : Matrix n n 𝕂} {k : ℕ} (nilpotent : N ^ k = 0) (t : 𝕂) :
    NormedSpace.exp (t • N) =
      ∑ i ∈ Finset.range k, ((i.factorial : ℚ)⁻¹) • (t ^ i • N ^ i) := by
  rw [NormedSpace.exp_eq_tsum_rat]
  change ∑' i : ℕ, ((i.factorial : ℚ)⁻¹) • (t • N) ^ i = _
  have vanish : ∀ i ∉ Finset.range k, ((i.factorial : ℚ)⁻¹) • (t • N) ^ i = 0 := by
    intro i hi
    have le : k ≤ i := not_lt.mp fun less => hi (Finset.mem_range.mpr less)
    rw [smul_pow, pow_eq_zero_of_le le nilpotent, smul_zero, smul_zero]
  rw [tsum_eq_sum vanish]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_pow]

/-- The exponential of a multiple of the identity. -/
theorem exp_scalar (c : 𝕂) :
    NormedSpace.exp (c • (1 : Matrix n n 𝕂)) = NormedSpace.exp c • (1 : Matrix n n 𝕂) := by
  rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal, Matrix.smul_one_eq_diagonal]
  exact congrArg Matrix.diagonal (Pi.exp_def (𝔸 := fun _ : n => 𝕂) fun _ => c)

/-- **One Jordan block**: an eigenvalue plus a nilpotent part. With
`exp_similar` this is the closed form for a matrix with one eigenvalue;
several blocks go through `Matrix.exp_blockDiagonal'`. -/
theorem exp_block {N : Matrix n n 𝕂} {k : ℕ} (nilpotent : N ^ k = 0) (eigenvalue t : 𝕂) :
    NormedSpace.exp (t • (eigenvalue • (1 : Matrix n n 𝕂) + N)) =
      NormedSpace.exp (t * eigenvalue) •
        ∑ i ∈ Finset.range k, ((i.factorial : ℚ)⁻¹) • (t ^ i • N ^ i) := by
  have commute : Commute ((t * eigenvalue) • (1 : Matrix n n 𝕂)) (t • N) :=
    ((Commute.one_left N).smul_left _).smul_right _
  rw [smul_add, smul_smul, Matrix.exp_add_of_commute _ _ commute, exp_scalar,
    exp_nilpotent nilpotent, Matrix.smul_mul, one_mul]
end
end Verin.Certificates.Matrices
