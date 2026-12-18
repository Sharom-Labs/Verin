module
public import Verin.Verified.Checking.Identity.Arithmetic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Squarefree.Basic

/-! Structure can be certified over a multivariate polynomial ring without
asserting that every coprime pair generates the unit ideal. For each variable,
a possibly different linear combination suffices if it is independent of
that variable and nonzero. -/
@[expose] public noncomputable section
namespace Verin.Verified.Checking.Structure
open MvPolynomial

variable {σ K : Type} [Field K]

/-- A local Bézout identity, after clearing denominators in all variables
except `i`. -/
def Local (i : σ) (p q : MvPolynomial σ K) : Prop :=
  ∃ a b, p * a + q * b ≠ 0 ∧ degreeOf i (p * a + q * b) = 0

private theorem degree_zero_of_local {i : σ} {p q d : MvPolynomial σ K}
    (h : Local i p q) (hp : d ∣ p) (hq : d ∣ q) : degreeOf i d = 0 := by
  obtain ⟨a,b,hn,hdeg⟩ := h
  obtain ⟨z,hz⟩ := dvd_add (dvd_mul_of_dvd_left hp a) (dvd_mul_of_dvd_left hq b)
  have hd : d ≠ 0 := by rintro rfl; simp_all
  have hzn : z ≠ 0 := by rintro rfl; simp_all
  rw [hz, degreeOf_mul_eq hd hzn] at hdeg
  omega

private theorem unit_of_degrees_zero {d : MvPolynomial σ K}
    (hn : d ≠ 0) (hd : ∀ i, degreeOf i d = 0) : IsUnit d := by
  have hv : d.vars = ∅ := by
    ext i; simp [mem_vars_iff_degreeOf_ne_zero, hd]
  have e := vars_eq_empty_iff_eq_C.mp hv
  nth_rw 1 [e]
  apply IsUnit.map
  apply isUnit_iff_ne_zero.mpr
  intro h; exact hn (by rw [e, h, map_zero])

/-- A global Bézout identity proves coprimality in any commutative ring. -/
theorem relative_of_bezout {R : Type} [CommRing R] {a b p q : R}
    (h : p * a + q * b = 1) : IsRelPrime p q := by
  intro d hp hq
  apply isUnit_of_dvd_one
  rw [← h]
  exact dvd_add (dvd_mul_of_dvd_left hp a) (dvd_mul_of_dvd_left hq b)

/-- Separate local witnesses prove coprimality, including pairs like `x,y`. -/
theorem relative_of_local {p q : MvPolynomial σ K}
    (hne : p ≠ 0 ∨ q ≠ 0) (h : ∀ i, Local i p q) : IsRelPrime p q := by
  intro d hp hq
  apply unit_of_degrees_zero (fun hz => ?_) (fun i => degree_zero_of_local (h i) hp hq)
  subst d
  simp_all

/-- Every divisor whose square divides `p` divides every formal derivative
of `p`, by the product rule. -/
theorem squarefree_of_local {p : MvPolynomial σ K}
    (hn : p ≠ 0) (h : ∀ i, Local i p (pderiv i p)) : Squarefree p := by
  intro d hd
  obtain ⟨z, e⟩ := hd
  have hdn : d ≠ 0 := by rintro rfl; simp_all
  have hdp : d ∣ p := ⟨d * z, by rw [e, mul_assoc]⟩
  apply unit_of_degrees_zero hdn
  intro i
  apply degree_zero_of_local (h i) hdp
  refine ⟨d * pderiv i z + (pderiv i d + pderiv i d) * z, ?_⟩
  rw [e, pderiv_mul, pderiv_mul]
  ring

end Verin.Verified.Checking.Structure
