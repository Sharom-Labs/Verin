module
public import Cedar.Theory.Recovery
@[expose] public section
namespace Cedar.Theory
open MvPolynomial

/-- The bound applies also at equality, with the last variable as a nonconstant factor. -/
theorem boundary : (4:ℝ)/2 < |(((Polynomial.X : Polynomial ℤ).eval 4:ℤ):ℝ)| := by
  apply large_factor Polynomial.X_ne_zero _ dvd_rfl (by simp)
  apply far_of_height (H := 1)
  · intro i; rw [Polynomial.coeff_X]; split <;> norm_num
  · norm_num

theorem recover_one (m : MonomialOrder ℕ) : Greatest (1 : P ℕ) 1 1 := by
  have prim : Primitive (1 : P ℕ) := by
    intro c h
    have d := map_dvd (Polynomial.evalRingHom 0) (map_dvd constantCoeff h)
    simpa [isUnit_iff_dvd_one] using d
  have far : Far (m.leadingCoeff (1 : P ℕ)) 4 := by
    rw [m.leadingCoeff_one]; apply far_of_height (H := 1)
    · intro i; rw [Polynomial.coeff_one]; split <;> norm_num
    · norm_num
  have t : Greatest (1 : P ℕ) 1 1 := ⟨dvd_rfl,dvd_rfl,fun _ d _ => d⟩
  have im : Greatest (atPoint 4 (1 : P ℕ)) (atPoint 4 1) 1 := by
    simp only [map_one]; exact ⟨dvd_rfl,dvd_rfl,fun _ d _ => d⟩
  exact cofactor m prim prim (.inl far) t im (by simp) (by simp) dvd_rfl 1 (by simp) (A := 1) (by simp) (by simp) (by decide)
end Cedar.Theory
