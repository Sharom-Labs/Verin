module
public import Verin.Verified.Checking.Algebra.Certificates
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! The two multiply-back conclusions of `gcd_cofactors_spec` also suffice
when the nonzero cofactors use disjoint indeterminates. They need not
satisfy a unit Bézout identity (consider `X` and `Y`). -/
@[expose] public noncomputable section
namespace Verin.Verified.Checking.Algebra
open MvPolynomial
variable {σ K : Type} [Field K]

/-- Combine the two checked products with `Structure.relative_sound`.
A unit ideal is not required, even in several indeterminates. -/
theorem gcd_relative {a b g p q : MvPolynomial σ K}
    (ha : a = g * p) (hb : b = g * q) (rel : IsRelPrime p q) :
    g ∣ a ∧ g ∣ b ∧ ∀ d, d ∣ a → d ∣ b → d ∣ g := by
  classical
  let := UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial σ K)
  refine ⟨⟨p,ha⟩, ⟨q,hb⟩, ?_⟩
  subst a b
  have unit := rel (gcd_dvd_left p q) (gcd_dvd_right p q)
  intro d da db
  exact (dvd_gcd da db).trans ((gcd_mul_left' g p q).dvd.trans
    (by simpa using mul_dvd_mul_left g (isUnit_iff_dvd_one.mp unit)))

private theorem vars_subset {p d : MvPolynomial σ K} (hp : p ≠ 0) (hd : d ∣ p) :
    d.vars ⊆ p.vars := by
  obtain ⟨q,rfl⟩ := hd
  intro i hi
  rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq (left_ne_zero_of_mul hp)
    (right_ne_zero_of_mul hp)]
  rw [mem_vars_iff_degreeOf_ne_zero] at hi
  omega

theorem gcd_disjoint {a b g p q : MvPolynomial σ K}
    (ha : a = g * p) (hb : b = g * q) (hp : p ≠ 0) (hq : q ≠ 0)
    (dis : Disjoint p.vars q.vars) :
    g ∣ a ∧ g ∣ b ∧ ∀ d, d ∣ a → d ∣ b → d ∣ g := by
  classical
  apply gcd_relative ha hb
  intro d dp dq
  have he : d.vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ hi =>
    Finset.disjoint_left.mp dis (vars_subset hp dp hi) (vars_subset hq dq hi)
  have e := vars_eq_empty_iff_eq_C.mp he
  rw [e]
  apply IsUnit.map
  apply isUnit_iff_ne_zero.mpr
  intro h
  exact (ne_zero_of_dvd_ne_zero hp dp) (by rw [e,h,map_zero])
end Verin.Verified.Checking.Algebra
