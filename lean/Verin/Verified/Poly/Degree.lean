module
public import Verin.Verified.Poly.Loops
@[expose] public section
open Aeneas Std Result WP Polynomial verin_polynomials.univariate
namespace Verin.Verified.Poly

theorem copyVec {α : Type} (c : core.clone.Clone α) (hc : ∀ x, c.clone x = ok x) (v : Vec α) :
    alloc.vec.CloneVec.clone c v ⦃ w => w = v ⦄ := by
  unfold alloc.vec.CloneVec.clone
  apply spec_bind (Slice.clone_spec (clone := c.clone) (s := v.slice) (fun x _ => hc x))
  rintro _ rfl; simp

theorem zDegree (x : ZP) (h : trimmed value x.coefficients.val) : integer.IntegerPolynomial.degree x
    ⦃ o => match o with
      | none => x.coefficients.val.length = 0 ∧ zVal x = 0
      | some d => x.coefficients.val.length = d.val+1 ∧ (zVal x).degree = d.val ⦄ := by
  simp [integer.IntegerPolynomial.degree,alloc.vec.Vec.is_empty]
  split
  · rename_i e; simp [e,zVal,dense,part]
  · rename_i ne; have pos := List.length_pos_iff.mpr ne
    step as ⟨d,hd⟩
    have l : x.coefficients.val.length = d.val+1 := by scalar_tac
    exact ⟨l,(topTerm h l).1⟩

theorem zLead (x : ZP) {d n : Nat} (h : trimmed value x.coefficients.val) (l : x.coefficients.val.length = d+1)
    (hx : Fits (ZB n) x.coefficients.val) : integer.IntegerPolynomial.leading_coefficient x
    ⦃ a => ZB n a ∧ value a = (zVal x).coeff d ∧ value a = (zVal x).leadingCoeff ∧ value a ≠ 0 ⦄ := by
  have ne : x.coefficients.val ≠ [] := List.ne_nil_of_length_pos (by omega)
  simp [integer.IntegerPolynomial.leading_coefficient,alloc.vec.Vec.is_empty,ne,integer_clone]
  step as ⟨i,hi⟩
  step as ⟨a,ha⟩; subst a
  have e : i.val = d := by scalar_tac
  have last := h (by omega)
  simp [l] at last
  exact ⟨hx _ _,by simp [e,zVal,inside value x.coefficients.val d (by omega)],by simp [e,zVal,(topTerm h l).2],by simpa [e] using last⟩

theorem zCopy (v : Vec Z) : alloc.vec.CloneVec.clone verin_arithmetic.integer.Integer.Insts.CoreCloneClone v ⦃ w => w = v ⦄ := by
  exact copyVec _ integer_clone v

theorem zClonePoly (x : ZP) : integer.IntegerPolynomial.Insts.CoreCloneClone.clone x ⦃ y => y = x ⦄ := by
  unfold integer.IntegerPolynomial.Insts.CoreCloneClone.clone
  apply spec_bind (zCopy _); rintro _ rfl; simp

theorem qDegree (x : QP) (h : trimmed ratValue x.coefficients.val) : rational.RationalPolynomial.degree x
    ⦃ o => match o with
      | none => x.coefficients.val.length = 0 ∧ qVal x = 0
      | some d => x.coefficients.val.length = d.val+1 ∧ (qVal x).degree = d.val ⦄ := by
  simp [rational.RationalPolynomial.degree,alloc.vec.Vec.is_empty]
  split
  · rename_i e; simp [e,qVal,dense,part]
  · rename_i ne; have pos := List.length_pos_iff.mpr ne
    step as ⟨d,hd⟩
    have l : x.coefficients.val.length = d.val+1 := by scalar_tac
    exact ⟨l,(topTerm h l).1⟩

theorem qLead (x : QP) {d n : Nat} (h : trimmed ratValue x.coefficients.val) (l : x.coefficients.val.length = d+1)
    (hx : Fits (QB n) x.coefficients.val) : rational.RationalPolynomial.leading_coefficient x
    ⦃ a => QB n a ∧ ratValue a = (qVal x).coeff d ∧ ratValue a = (qVal x).leadingCoeff ∧ ratValue a ≠ 0 ⦄ := by
  have ne : x.coefficients.val ≠ [] := List.ne_nil_of_length_pos (by omega)
  simp [rational.RationalPolynomial.leading_coefficient,alloc.vec.Vec.is_empty,ne,qclone]
  step as ⟨i,hi⟩
  step as ⟨a,ha⟩; subst a
  have e : i.val = d := by scalar_tac
  have last := h (by omega)
  simp [l] at last
  exact ⟨hx _ _,by simp [e,qVal,inside ratValue x.coefficients.val d (by omega)],by simp [e,qVal,(topTerm h l).2],by simpa [e] using last⟩

theorem qCopy (v : Vec Q) : alloc.vec.CloneVec.clone verin_arithmetic.rational.Rational.Insts.CoreCloneClone v ⦃ w => w = v ⦄ := by
  exact copyVec _ qclone v

theorem qClonePoly (x : QP) : rational.RationalPolynomial.Insts.CoreCloneClone.clone x ⦃ y => y = x ⦄ := by
  unfold rational.RationalPolynomial.Insts.CoreCloneClone.clone
  apply spec_bind (qCopy _); rintro _ rfl; simp

end Verin.Verified.Poly
