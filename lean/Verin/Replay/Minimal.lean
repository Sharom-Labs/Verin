module
public import Verin.Replay.Isolation
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Data.Rat.Lemmas
@[expose] public section
namespace Verin.Replay
open Polynomial

theorem quadraticIrreducible (a b c : ℚ) (ha : a ≠ 0)
    (disc : ¬IsSquare (b^2-4*a*c)) : Irreducible (C a * X^2 + C b * X + C c) := by
  let q := C a * X^2 + C b * X + C c
  have hd : q.natDegree = 2 := by unfold q; compute_degree!
  apply (irreducible_iff_roots_eq_zero_of_degree_le_three (p:=q) hd.ge (by omega)).mpr
  apply Multiset.eq_zero_of_forall_notMem
  intro x h
  have z := (mem_roots'.mp h).2
  simp [q,IsRoot.def] at z
  exact disc ⟨2*a*x+b,by linear_combination -4*a*z⟩

/-- A box excluding the other quadratic root suffices even if the two
expressions for the enclosed root have different syntax. -/
theorem quadraticUnique (a b c : ℚ) (box : Set ℂ) (z : ℂ)
    (hz : z ∈ box) (zero : aeval z (C a * X^2 + C b * X + C c) = 0)
    (sep : ∀ w ∈ box, (a : ℂ)*(w+z)+b ≠ 0) :
    ∃! w, w ∈ box ∧ aeval w (C a * X^2 + C b * X + C c) = 0 := by
  refine ⟨z,⟨hz,zero⟩,?_⟩
  rintro w ⟨hw,e⟩
  simp at e zero
  have h : (w-z)*((a : ℂ)*(w+z)+b) = 0 := by linear_combination e-zero
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sep w hw))
end Verin.Replay
