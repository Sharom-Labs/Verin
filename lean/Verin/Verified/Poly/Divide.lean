module
public import Verin.Verified.Poly.Degree
@[expose] public section
open Aeneas Std Result WP Polynomial verin_polynomials.univariate
namespace Verin.Verified.Poly

/-- For a nonempty divisor the number of pivot positions, zero for a zero
    dividend or one of smaller degree. -/
def pivots (a b : Nat) := a+1-b

set_option maxHeartbeats 700000 in
theorem qDivide (a b : QP) {n m : Nat} (fa : Fits (QB n) a.coefficients.val) (fb : Fits (QB m) b.coefficients.val)
    (ta : trimmed ratValue a.coefficients.val) (tb : trimmed ratValue b.coefficients.val)
    (cap : workspace (allowance n m (pivots a.coefficients.val.length b.coefficients.val.length)))
    (run : Exec) (hr : ready (some run)) : rational.division.RationalPolynomial.divide_with_remainder a b run
    ⦃ out => if qVal b = 0 then out = .Err .DivisionByZero else
      success (DividesWith qValid qVal (qVal a) (qVal b)) out ⦄ := by
  unfold rational.division.RationalPolynomial.divide_with_remainder
  apply spec_bind (qDegree b tb)
  rintro (_|d) hb
  · simp [hb.2]
  obtain ⟨lb,db⟩ := hb
  have nz : qVal b ≠ 0 := by intro h; simp [h] at db
  simp only [ite_eq_right nz]
  apply spec_bind (qDegree a ta)
  rintro (_|g) ha
  · apply spec_bind qZero
    rintro x ⟨hx,ex⟩
    simp only [spec_ok]; exact ⟨(x,x),rfl,hx,hx,by simp [ha.2,ex],by simp [ex,db]⟩
  obtain ⟨la,da⟩ := ha
  dsimp only; split
  · have lt : g.val < d.val := by scalar_tac
    apply spec_bind qZero; rintro x ⟨hx,ex⟩
    apply spec_bind (qClonePoly a); intro ac eac; subst ac
    simp only [spec_ok]
    exact ⟨(x,a),rfl,hx,⟨qFits fa,ta⟩,by simp [ex],by simpa [da,db] using lt⟩
  have ge : d.val ≤ g.val := by scalar_tac
  apply spec_bind (qLead b tb lb fb)
  rintro y ⟨hy,ey,ly,ny⟩
  apply spec_bind (reciprocal_spec _ hy.1 ny)
  rintro _ ⟨inv,rfl,⟨hn,en⟩,wi⟩
  have hi : QB m inv := ⟨hn,wi.trans hy.2⟩
  have ei : ratValue inv * (qVal b).coeff d.val = 1 := by rw [en,← ey,inv_mul_cancel₀ ny]
  simp [core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (qCopy a.coefficients); rintro _ rfl
  simp [rat_zero]
  have := a.coefficients.property
  step as ⟨u,hu⟩; step as ⟨v,hv⟩
  apply spec_bind (alloc.vec.from_elem_spec verin_arithmetic.rational.Rational.Insts.CoreCloneClone q0 v (qclone _))
  rintro w ⟨hw,_⟩
  step as ⟨l,hl⟩
  have el : pivots a.coefficients.val.length b.coefficients.val.length = l.val := by unfold pivots; omega
  rw [el] at cap
  have loopSpec := qLoop a.coefficients w l b inv run hr fa (by rw [hw,show v.val = l.val by omega]) fb hi ei lb db (by omega) cap
  simpa only [map_one,one_pow,one_mul] using! loopSpec

set_option maxHeartbeats 700000 in
theorem zDivide (a b : ZP) {n m : Nat} (fa : Fits (ZB n) a.coefficients.val) (fb : Fits (ZB m) b.coefficients.val)
    (ta : trimmed value a.coefficients.val) (tb : trimmed value b.coefficients.val)
    (unit : (zVal b).leadingCoeff = 1 ∨ (zVal b).leadingCoeff = -1)
    (cap : workspace (allowance n m (pivots a.coefficients.val.length b.coefficients.val.length)))
    (run : Exec) (hr : ready (some run)) : integer.division.IntegerPolynomial.divide_with_remainder a b run
    ⦃ out => if zVal b = 0 then out = .Err .DivisionByZero else
      success (DividesWith zValid zVal (zVal a) (zVal b)) out ⦄ := by
  unfold integer.division.IntegerPolynomial.divide_with_remainder integer.division.long_division
  apply spec_bind (zDegree b tb)
  rintro (_|d) hb
  · simp [hb.2]
  obtain ⟨lb,db⟩ := hb
  have nz : zVal b ≠ 0 := by intro h; simp [h] at db
  simp only [ite_eq_right nz]
  apply spec_bind (zDegree a ta)
  rintro (_|g) ha
  · apply spec_bind zZero
    rintro x ⟨hx,ex⟩
    simp only [spec_ok]; exact ⟨(x,x),rfl,hx,hx,by simp [ha.2,ex],by simp [ex,db]⟩
  obtain ⟨la,da⟩ := ha
  dsimp only; split
  · have lt : g.val < d.val := by scalar_tac
    apply spec_bind zZero; rintro x ⟨hx,ex⟩
    apply spec_bind (zClonePoly a); intro ac eac; subst ac
    simp only [spec_ok]
    exact ⟨(x,a),rfl,hx,⟨zFits fa,ta⟩,by simp [ex],by simpa [da,db] using lt⟩
  have ge : d.val ≤ g.val := by scalar_tac
  apply spec_bind (zLead b tb lb fb)
  rintro y ⟨hy,ey,ly,ny⟩
  apply spec_bind (zCopy a.coefficients); rintro _ rfl
  simp [verin_arithmetic.integer.Integer.ZERO,verin_arithmetic.integer.Integer.small]
  have := a.coefficients.property
  step as ⟨u,hu⟩; step as ⟨v,hv⟩
  apply spec_bind (alloc.vec.from_elem_spec verin_arithmetic.integer.Integer.Insts.CoreCloneClone z0 v (integer_clone _))
  rintro w ⟨hw,_⟩
  step as ⟨l,hl⟩
  have el : pivots a.coefficients.val.length b.coefficients.val.length = l.val := by unfold pivots; omega
  rw [el] at cap
  have loopSpec := zLoop a.coefficients w l b y run hr fa (by rw [hw,show v.val = l.val by omega]) fb hy ey (by rwa [ly]) lb db (by omega) cap
  simpa only [map_one,one_pow,one_mul] using! loopSpec

set_option maxHeartbeats 700000 in
theorem pseudoDivide (a b : ZP) {n m : Nat} (fa : Fits (ZB n) a.coefficients.val) (fb : Fits (ZB m) b.coefficients.val)
    (ta : trimmed value a.coefficients.val) (tb : trimmed value b.coefficients.val)
    (cap : workspace (allowance n m (pivots a.coefficients.val.length b.coefficients.val.length)))
    (run : Exec) (hr : ready (some run)) : integer.division.IntegerPolynomial.pseudo_divide a b run
    ⦃ out => if zVal b = 0 then out = .Err .DivisionByZero else
      success (DividesWith zValid zVal (C (zVal b).leadingCoeff ^ (pivots a.coefficients.val.length b.coefficients.val.length) * zVal a) (zVal b)) out ⦄ := by
  unfold integer.division.IntegerPolynomial.pseudo_divide
  apply spec_bind (zDegree b tb)
  rintro (_|d) hb
  · simp [hb.2]
  obtain ⟨lb,db⟩ := hb
  have nz : zVal b ≠ 0 := by intro h; simp [h] at db
  simp only [ite_eq_right nz]
  apply spec_bind (zDegree a ta)
  rintro (_|g) ha
  · apply spec_bind zZero
    rintro x ⟨hx,ex⟩
    simp only [spec_ok]; exact ⟨(x,x),rfl,hx,hx,by simp [ha.2,ex],by simp [ex,db]⟩
  obtain ⟨la,da⟩ := ha
  dsimp only; split
  · have lt : g.val < d.val := by scalar_tac
    apply spec_bind zZero; rintro x ⟨hx,ex⟩
    apply spec_bind (zClonePoly a); intro ac eac; subst ac
    simp only [spec_ok]
    exact ⟨(x,a),rfl,hx,⟨zFits fa,ta⟩,by simp [ex,show pivots a.coefficients.val.length b.coefficients.val.length = 0 by unfold pivots; omega],by simpa [da,db] using lt⟩
  have ge : d.val ≤ g.val := by scalar_tac
  apply spec_bind (zLead b tb lb fb)
  rintro y ⟨hy,ey,ly,ny⟩
  apply spec_bind (zCopy a.coefficients); rintro _ rfl
  simp [verin_arithmetic.integer.Integer.ZERO,verin_arithmetic.integer.Integer.small]
  have := a.coefficients.property
  step as ⟨u,hu⟩; step as ⟨v,hv⟩
  apply spec_bind (alloc.vec.from_elem_spec verin_arithmetic.integer.Integer.Insts.CoreCloneClone z0 v (integer_clone _))
  rintro w ⟨hw,_⟩
  step as ⟨l,hl⟩
  have el : pivots a.coefficients.val.length b.coefficients.val.length = l.val := by unfold pivots; omega
  rw [el] at cap
  have loopSpec := pseudoLoop a.coefficients w l b y run hr fa (by rw [hw,show v.val = l.val by omega]) fb hy ey lb db (by omega) cap
  simpa only [el,ly] using! loopSpec

end Verin.Verified.Poly
