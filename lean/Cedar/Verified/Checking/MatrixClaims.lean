module
public import Cedar.Verified.Checking.Bases
public import Cedar.Verified.Checking.Minors
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Acceptance of scalar and matrix outputs, with equality to the claimed
    value rather than just a property of intermediates. -/
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic
open cedar_checking.core.gaussian cedar_checking.core.matrix
namespace Cedar.Verified.Checking.Dense
open Poly (Exec)
open Returned
variable {m n l : ℕ} {a b z : PointMatrix} {A : Mat m n} {B : Mat n l}

theorem determinant {M : Mat n n} (ha : Stores a M) {s : PointReduction} {run : Exec}
    (h : row_reduce a run = ok (.Ok s)) {x : Gaussian} {v : ℂ} (hx : Entry x v)
    (eq : Gaussian.Insts.CoreCmpPartialEqGaussian.eq s.determinant x = ok true) : M.det = v := by
  have det := (rowReduce ha h).determinant
  rw [← det.2,← hx.2]; exact (post (equalOk det.1 hx.1) eq).mp rfl

theorem rref {R : Mat m n} (ha : Stores a A) (hb : Stores b R)
    {s : PointReduction} {run : Exec} (h : row_reduce a run = ok (.Ok s))
    (eq : PointMatrix.same s.reduced b = ok true) :
    (∃ E : Mat m m, E.det ≠ 0 ∧ R = E*A) ∧ Form R (pivots s) n := by
  obtain ⟨E,ne,hs,form,_⟩ := rowReduce ha h
  rw [← same hs hb eq]; exact ⟨⟨E,ne,rfl⟩,form⟩

theorem echelonForm {R : Mat m n} (ha : Stores a A) (hb : Stores b R)
    {s t : PointReduction} {run : Exec} (h : row_reduce a run = ok (.Ok s))
    (g : row_reduce b run = ok (.Ok t)) (shape : PointMatrix.is_echelon b = ok true)
    (eq : PointMatrix.same t.reduced s.reduced = ok true) : Staircase R 0 0 ∧
    ∃ E F : Mat m m, E.det ≠ 0 ∧ F.det ≠ 0 ∧ F*R = E*A := by
  obtain ⟨E,ne,hs,_⟩ := rowReduce ha h
  obtain ⟨F,nf,ht,_⟩ := rowReduce hb g
  exact ⟨echelon hb shape,E,F,ne,nf,same ht hs eq⟩

theorem nilpotent {M : Mat m m} (ha : Stores a M) {run : Exec} {v : Bool}
    (h : PointMatrix.power a a.rows run = ok (.Ok z)) (eq : PointMatrix.is_zero z = ok v) :
    v = true ↔ IsNilpotent M := by
  rw [zero (power ha h) eq,ha.rows]
  refine ⟨fun e => ⟨m,e⟩,fun e => ?_⟩
  have cp := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent e).eq_zero
  simpa only [cp,Fintype.card_fin,map_pow,Polynomial.aeval_X] using M.aeval_self_charpoly
