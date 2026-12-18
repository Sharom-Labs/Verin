module
public import Verin.Verified.Poly.Divide

@[expose] public noncomputable section
namespace Verin.Verified.Checking.Structure
open Aeneas Std Result WP Polynomial Verin.Verified.Poly

/-- A nonzero reduced pseudo-remainder excludes divisibility over ℚ,
including when the proposed divisor is not monic. -/
theorem pseudo_remainder_excludes {f g q r : ℤ[X]} {k : ℕ}
    (eq : C g.leadingCoeff ^ k * f = q*g + r)
    (smaller : r.degree < g.degree) (nonzero : r ≠ 0) :
    ¬ g.map (Int.castRingHom ℚ) ∣ f.map (Int.castRingHom ℚ) := by
  let φ := Int.castRingHom ℚ
  have inj : Function.Injective φ := Int.cast_injective
  intro dvd
  have ed := congrArg (Polynomial.map φ) eq
  simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow] at ed
  have dr : g.map φ ∣ r.map φ := by
    have d := dvd_sub (dvd.mul_left ((C g.leadingCoeff).map φ ^ k))
      (dvd_mul_left (g.map φ) (q.map φ))
    rw [ed,add_sub_cancel_left] at d
    exact d
  have rne : r.map φ ≠ 0 := fun e => nonzero ((Polynomial.map_injective φ inj) (by simpa using e))
  have dl := degree_le_of_dvd dr rne
  rw [degree_map_eq_of_injective inj,degree_map_eq_of_injective inj] at dl
  exact smaller.not_ge dl

/-- Connect the extracted pseudo-division kernel to a nondivisibility
check. An empty remainder, error or interrupted calculation does not
prove nondivisibility. -/
theorem pseudo_divide_excludes (a b q r : ZP) {n m : Nat}
    (fa : Fits (ZB n) a.coefficients.val) (fb : Fits (ZB m) b.coefficients.val)
    (ta : trimmed value a.coefficients.val) (tb : trimmed value b.coefficients.val)
    (cap : workspace (allowance n m (pivots a.coefficients.val.length b.coefficients.val.length)))
    (run : Exec) (hr : ready (some run)) (bn : zVal b ≠ 0)
    (h : verin_polynomials.univariate.integer.division.IntegerPolynomial.pseudo_divide a b run = ok (.Ok (q,r)))
    (nonempty : r.coefficients.val ≠ []) :
    ¬ (zVal b).map (Int.castRingHom ℚ) ∣ (zVal a).map (Int.castRingHom ℚ) := by
  have out := pseudoDivide a b fa fb ta tb cap run hr
  rw [h, spec_ok, ite_eq_right bn] at out
  obtain ⟨pair,eq,valid,vr,identity,small⟩ := out
  cases eq
  have pos := List.length_pos_iff.mpr nonempty
  have d := dense_degree vr.2 pos
  apply pseudo_remainder_excludes identity small
  intro z
  change dense value r.coefficients.val = 0 at z
  rw [z, degree_zero] at d
  exact WithBot.bot_ne_coe d

end Verin.Verified.Checking.Structure
