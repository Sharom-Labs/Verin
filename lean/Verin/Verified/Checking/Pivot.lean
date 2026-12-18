module
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Complex.Basic

/-! One simultaneous Gauss–Jordan pivot. The rank-one determinant lemma
    accounts for all row additions and the scaling in one step. -/
@[expose] public section
namespace Verin.Verified.Checking.Dense
noncomputable section
open Matrix
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ
variable {m n : ℕ} (A : Mat m n) (r f : Fin m) (c : Fin n)

def pivot : Mat m n := Matrix.of fun i j =>
  let k := if i = f then r else i
  let v := A f j * (A f c)⁻¹
  if i = r then v else A k j + -(A k c * v)

def signed (x : ℂ) := if f = r then x else -x

private def change (u : Fin m → ℂ) : Mat m m :=
  1 + replicateCol Unit u * replicateRow Unit (Pi.single r (1 : ℂ))

private theorem change_mul (u : Fin m → ℂ) (i : Fin m) (j : Fin n) :
    (change r u * A) i j = A i j + u i * A r j := by
  rw [change,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc]
  simp [Matrix.mul_apply,Pi.single_apply]

private theorem change_det (u : Fin m → ℂ) :
    (change r u).det = 1 + u r := by
  rw [change,det_one_add_replicateCol_mul_replicateRow,single_dotProduct,one_mul]

theorem pivot_factor (hn : A f c ≠ 0) :
    ∃ E : Mat m m, pivot A r f c = E * A ∧ E.det * signed r f (A f c) = 1 := by
  let σ := Equiv.swap r f
  let S : Mat m m := (1 : Mat m m).submatrix σ id
  let u := fun i => if i = r then (A f c)⁻¹ - 1 else -(A (σ i) c * (A f c)⁻¹)
  refine ⟨change r u * S,?_,?_⟩
  · have hs : S * A = A.submatrix σ id := by
      simpa using Matrix.one_submatrix_mul σ (Equiv.refl _) A
    rw [Matrix.mul_assoc,hs]
    ext i j
    rw [change_mul]
    by_cases h : i = r
    · subst i; simp [pivot,u,σ]; ring
    have e : σ i = if i = f then r else i := by
      by_cases b : i = f
      · subst i; simp [σ]
      simp [σ,b,Equiv.swap_apply_of_ne_of_ne h b]
    simp [pivot,u,h,show σ r = f by simp [σ],e]; ring
  · rw [det_mul,change_det]
    by_cases h : f = r
    · subst f; simp [S,σ,signed,u,inv_mul_cancel₀ hn]
    simp [S,σ,signed,u,h,det_permute,Ne.symm h,inv_mul_cancel₀ hn]
