module
public import Verin.Verified.Checking.GaussianField
public import Verin.Verified.Poly.RationalDivision
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The two supports need not agree. Only the coefficients are extended
    from ℚ to ℚ(i); the indeterminates are fixed by conjugation. -/
@[expose] public noncomputable section
namespace Verin.Verified.Checking.Identity
open Poly.Multivariate (Polynomial)
open Verin.Verified.Checking.Dense (QI)
open MvPolynomial (C)
variable {n : ℕ}

abbrev RatPoly (n : ℕ) := Polynomial n ℚ
abbrev GPoly (n : ℕ) := Polynomial n QI

def unitI : QI := ⟨Complex.I,Subfield.subset_closure (Set.mem_singleton _)⟩

theorem i_sq : unitI * unitI = -1 := by
  apply Subtype.ext; exact Complex.I_mul_I

def extend : RatPoly n →+* GPoly n := MvPolynomial.map (algebraMap ℚ QI)

def combine (a b : RatPoly n) : GPoly n := extend a + C unitI * extend b

private theorem parts (a b : ℚ) (e : algebraMap ℚ QI a + unitI * algebraMap ℚ QI b = 0) :
    a = 0 ∧ b = 0 := by
  have v := congrArg QI.subtype e
  have h : (a : ℂ) + Complex.I * (b : ℂ) = 0 := by
    simpa [map_add,map_mul,unitI] using v
  simpa [Complex.ext_iff] using h

theorem combine_zero (a b : RatPoly n) : combine a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro eq
    have h (m : Fin n →₀ ℕ) : a.coeff m = 0 ∧ b.coeff m = 0 := by
      apply parts
      simpa [combine,extend,MvPolynomial.coeff_map] using congrArg (fun p : GPoly n => p.coeff m) eq
    constructor
    · ext m; simpa using (h m).1
    · ext m; simpa using (h m).2
  · rintro ⟨rfl,rfl⟩; simp [combine]

theorem extend_ne {a : RatPoly n} (h : a ≠ 0) : extend a ≠ 0 := by
  intro e; apply h; exact ((combine_zero a 0).mp (by simp [combine,e])).1

theorem combine_mul (a b c d : RatPoly n) :
    combine (a*c-b*d) (a*d+b*c) = combine a b * combine c d := by
  have h : (C unitI : GPoly n)^2 = -1 := by rw [sq,← map_mul,i_sq,map_neg,map_one]
  simp only [combine,map_sub,map_mul,map_add]
  linear_combination -extend b * extend d * h

theorem combine_scale (a b c : RatPoly n) :
    combine (a*c) (b*c) = combine a b * extend c := by simp only [combine,map_mul]; ring

theorem norm_eq (a b : RatPoly n) : combine a b * combine a (-b) = extend (a*a + b*b) := by
  rw [← combine_mul]; simp [combine,mul_comm]

theorem conjugate_mul (a b c d : RatPoly n) :
    combine (a*c+b*d) (b*c-a*d) = combine a b * combine c (-d) := by
  rw [← combine_mul]; simp [sub_eq_add_neg,add_comm]
