module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Each Bareiss step is a block elimination identity over an integral
    domain. The previous pivot need not be a unit: exact division is used
    only as the equation that rescales the entire trailing matrix. -/
@[expose] public noncomputable section
namespace Verin.Verified.Checking.Bareiss
open Matrix

variable {R : Type*} [CommRing R] [IsDomain R]

private def splitIndex (k : ℕ) : Fin 1 ⊕ Fin k ≃ Fin (k + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))

private theorem split_left (k : ℕ) (i : Fin 1) : splitIndex k (Sum.inl i) = 0 := by
  have : i = 0 := Subsingleton.elim _ _
  subst i; rfl

private theorem split_right (k : ℕ) (i : Fin k) : splitIndex k (Sum.inr i) = i.succ :=
  Fin.ext (by simp [splitIndex])

omit [CommRing R] [IsDomain R] in
private theorem blocks {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    A.submatrix (splitIndex k) (splitIndex k) =
      fromBlocks (fun _ _ : Fin 1 => A 0 0) (fun (_ : Fin 1) j => A 0 j.succ)
        (fun i (_ : Fin 1) => A i.succ 0) (fun i j => A i.succ j.succ) := by
  ext i j
  cases i <;> cases j <;> simp [submatrix, fromBlocks, split_left, split_right]

/-- The rescaling is forced by the determinant of the lower triangular
    elimination multiplier. Cancelling just one nonzero pivot leaves
    precisely the powers needed by the recursive fraction-free invariant. -/
theorem trailing_det {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) R)
    (B : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (d : R) (hp : A 0 0 ≠ 0)
    (h : ∀ i j, d * B i j = A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ) :
    d ^ (k + 1) * B.det = A 0 0 ^ k * A.det := by
  let a : Matrix (Fin 1) (Fin 1) R := fun _ _ => A 0 0
  let b : Matrix (Fin 1) (Fin (k+1)) R := fun _ j => A 0 j.succ
  let c : Matrix (Fin (k+1)) (Fin 1) R := fun i _ => A i.succ 0
  let f : Matrix (Fin (k+1)) (Fin (k+1)) R := fun i j => A i.succ j.succ
  let E := fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 (-c) (A 0 0 • (1 : Matrix (Fin (k+1)) (Fin (k+1)) R))
  have entry : E * fromBlocks a b c f = fromBlocks a b 0 (d • B) := by
    unfold E
    rw [fromBlocks_multiply]
    have left : -c * a + (A 0 0 • (1 : Matrix (Fin (k+1)) (Fin (k+1)) R)) * c = 0 := by
      simp only [smul_mul, Matrix.one_mul]
      ext i j
      rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.neg_apply, Matrix.smul_apply]
      simp [a, c, mul_comm]
    have right : -c * b + (A 0 0 • (1 : Matrix (Fin (k+1)) (Fin (k+1)) R)) * f = d • B := by
      simp only [smul_mul, Matrix.one_mul]
      ext i j
      rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.neg_apply, Matrix.smul_apply, Matrix.smul_apply]
      simp [b, c, f, h, sub_eq_add_neg, add_comm]
    rw [left, right]
    simp
  have e : E.det = A 0 0 ^ (k + 1) := by simp [E]
  have t := congrArg Matrix.det entry
  rw [Matrix.det_mul, e, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul] at t
  have base : (fromBlocks a b c f).det = A.det := by
    rw [← show A.submatrix (splitIndex (k + 1)) (splitIndex (k + 1)) = fromBlocks a b c f
      from blocks A]
    exact Matrix.det_submatrix_equiv_self _ _
  rw [base, Matrix.det_unique a, show a default default = A 0 0 from rfl, Fintype.card_fin] at t
  apply mul_left_cancel₀ hp
  rw [← t, pow_succ, mul_comm (A 0 0 ^ k), mul_assoc]

omit [IsDomain R] in
/-- A pivot may be moved into the first row; the rest of the columns keep
    their order. A row swap reverses the sign only if the rows differ. -/
theorem swapped_det {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (r : Fin (k + 1)) :
    (A.submatrix (Equiv.swap 0 r) id).det = (if r = 0 then A.det else -A.det) := by
  rw [Matrix.det_permute]
  by_cases h : r = 0
  · subst r; simp
  · simp [h, Equiv.Perm.sign_swap (Ne.symm h)]

end Verin.Verified.Checking.Bareiss
