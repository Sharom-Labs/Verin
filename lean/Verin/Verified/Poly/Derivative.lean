module
public import Verin.Verified.Poly.PowerIndex
@[expose] public section
open Aeneas Std Result WP Polynomial verin_polynomials.univariate
namespace Verin.Verified.Poly

theorem zDerivative (x : ZP) {n : Nat} (hx : Fits (ZB n) x.coefficients.val) (tx : trimmed value x.coefficients.val)
    (cap : workspace (n+1)) (run : Exec) (hr : ready (some run)) :
    integer.evaluation.IntegerPolynomial.derivative x run ⦃ success (zRep (derivative (zVal x))) ⦄ := by
  unfold integer.evaluation.IntegerPolynomial.derivative
  dsimp only; split
  · have h : x.coefficients.val.length ≤ 1 := by scalar_tac
    have e : derivative (zVal x) = 0 := by
      ext i; rw [coeff_derivative,zVal,outside _ _ _ (by omega),zero_mul,coeff_zero]
    rw [e]; apply spec_bind zZero; intro y hy; simp only [spec_ok]; exact ⟨y,rfl,hy⟩
  have pos : 1 < x.coefficients.val.length := by scalar_tac
  step as ⟨l,hl⟩
  unfold integer.evaluation.IntegerPolynomial.derivative_loop
  apply loop.spec_decr_nat (fun (_,i) => x.coefficients.val.length-i.val) (fun (v,i) =>
    1 ≤ i.val ∧ i.val ≤ x.coefficients.val.length ∧ Builds valid value (derivative (zVal x)) v.val (i.val-1))
  · rintro ⟨v,i⟩ ⟨lo,le,b⟩
    have := b.size
    simp only [integer.evaluation.IntegerPolynomial.derivative_loop.body]
    split
    · have lt : i.val < x.coefficients.val.length := by scalar_tac
      simp only [lift,bind_ok]
      apply spec_bind (zIndex (UScalar.cast .U64 i))
      rintro a ⟨ha,ea⟩
      step as ⟨c,hc⟩; subst c
      apply spec_bind (zTimes (hx _ lt) ha run hr cap)
      rintro _ ⟨y,rfl,hy,ey⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨w,hw⟩; step as ⟨j,hj⟩
      refine ⟨by omega,by omega,?_,by omega⟩
      rw [hw,show j.val-1 = i.val-1+1 by omega]; apply b.push hy.1
      rw [coeff_derivative,zVal,Nat.sub_add_cancel lo,inside _ _ _ lt,ey,ea,usize64]
      rw [← Nat.cast_add_one,Nat.sub_add_cancel lo]
    · have eq : i.val = x.coefficients.val.length := by scalar_tac
      rw [eq] at b
      have e := b.finish (by intro k hk; rw [coeff_derivative,zVal,outside _ _ _ (by omega),zero_mul])
      have t := b.trim (by
        intro h; rw [coeff_derivative,zVal,show x.coefficients.val.length-1-1+1 = x.coefficients.val.length-1 by omega,
          inside _ _ _ (by omega)]
        exact mul_ne_zero (tx (by omega)) (by positivity))
      apply spec_bind (zRaw v b.2.1 t)
      intro y hy; simp only [spec_ok]; exact ⟨y,rfl,by rwa [e] at hy⟩
  · exact ⟨by decide,by scalar_tac,start _ _ _⟩

theorem qDerivative (x : QP) {n : Nat} (hx : Fits (QB n) x.coefficients.val) (tx : trimmed ratValue x.coefficients.val)
    (cap : workspace (n+1)) (run : Exec) (hr : ready (some run)) :
    rational.arithmetic.RationalPolynomial.derivative x run ⦃ success (qRep (derivative (qVal x))) ⦄ := by
  unfold rational.arithmetic.RationalPolynomial.derivative
  dsimp only; split
  · have h : x.coefficients.val.length ≤ 1 := by scalar_tac
    have e : derivative (qVal x) = 0 := by
      ext i; rw [coeff_derivative,qVal,outside _ _ _ (by omega),zero_mul,coeff_zero]
    rw [e]; apply spec_bind qZero; intro y hy; simp only [spec_ok]; exact ⟨y,rfl,hy⟩
  have pos : 1 < x.coefficients.val.length := by scalar_tac
  step as ⟨l,hl⟩
  unfold rational.arithmetic.RationalPolynomial.derivative_loop
  apply loop.spec_decr_nat (fun (_,i) => x.coefficients.val.length-i.val) (fun (v,i) =>
    1 ≤ i.val ∧ i.val ≤ x.coefficients.val.length ∧ Builds Normal ratValue (derivative (qVal x)) v.val (i.val-1))
  · rintro ⟨v,i⟩ ⟨lo,le,b⟩
    have := b.size
    simp only [rational.arithmetic.RationalPolynomial.derivative_loop.body]
    split
    · have lt : i.val < x.coefficients.val.length := by scalar_tac
      simp only [lift,bind_ok]
      rw [← Aeneas.Std.bind_assoc]; apply spec_bind (qIndex (UScalar.cast .U64 i))
      rintro a ⟨ha,ea⟩
      step as ⟨c,hc⟩; subst c
      apply spec_bind (qTimes (hx _ lt) ha run hr cap)
      rintro _ ⟨y,rfl,hy,ey⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨w,hw⟩; step as ⟨j,hj⟩
      refine ⟨by omega,by omega,?_,by omega⟩
      rw [hw,show j.val-1 = i.val-1+1 by omega]; apply b.push hy.1
      rw [coeff_derivative,qVal,Nat.sub_add_cancel lo,inside _ _ _ lt,ey,ea,usize64]
      rw [← Nat.cast_add_one,Nat.sub_add_cancel lo]
    · have eq : i.val = x.coefficients.val.length := by scalar_tac
      rw [eq] at b
      have e := b.finish (by intro k hk; rw [coeff_derivative,qVal,outside _ _ _ (by omega),zero_mul])
      have t := b.trim (by
        intro h; rw [coeff_derivative,qVal,show x.coefficients.val.length-1-1+1 = x.coefficients.val.length-1 by omega,
          inside _ _ _ (by omega)]
        exact mul_ne_zero (tx (by omega)) (by positivity))
      apply spec_bind (qRaw v b.2.1 t)
      intro y hy; simp only [spec_ok]; exact ⟨y,rfl,by rwa [e] at hy⟩
  · exact ⟨by decide,by scalar_tac,start _ _ _⟩

end Verin.Verified.Poly
