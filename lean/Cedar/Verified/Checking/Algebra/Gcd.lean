module
public import Cedar.Verified.Checking.Algebra.Certificates
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! The two multiply-back conclusions of `gcd_cofactors_spec` also suffice
when the nonzero cofactors use disjoint indeterminates. They need not
satisfy a unit Bézout identity (consider `X` and `Y`). -/
@[expose] public noncomputable section
namespace Cedar.Verified.Checking.Algebra
open MvPolynomial
variable {σ K : Type} [Field K]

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
  let := UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial σ K)
  refine ⟨⟨p,ha⟩, ⟨q,hb⟩, ?_⟩
  subst a b
  have he : (gcd p q).vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ hi =>
    Finset.disjoint_left.mp dis (vars_subset hp (gcd_dvd_left p q) hi)
      (vars_subset hq (gcd_dvd_right p q) hi)
  have unit : IsUnit (gcd p q) := by
    have e := vars_eq_empty_iff_eq_C.mp he
    rw [e]
    apply IsUnit.map
    apply isUnit_iff_ne_zero.mpr
    intro h
    exact (ne_zero_of_dvd_ne_zero hp (gcd_dvd_left p q)) (by rw [e,h,map_zero])
  intro d da db
  exact (dvd_gcd da db).trans ((gcd_mul_left' g p q).dvd.trans
    (by simpa using mul_dvd_mul_left g (isUnit_iff_dvd_one.mp unit)))
end Cedar.Verified.Checking.Algebra
