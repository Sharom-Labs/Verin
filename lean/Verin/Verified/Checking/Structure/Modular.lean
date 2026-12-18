module
public import Verin.Verified.Poly.ModDerivative
public import Verin.Verified.Checking.Structure.FiniteField
public import Verin.Verified.Poly.ModSum
public import Verin.Verified.Checking.Arithmetic
public import Verin.Extracted.Checking.Gaussian
import all Verin.Extracted.Checking.Gaussian

@[expose] public section
namespace Verin.Verified.Checking.Structure
open Aeneas Std Result WP Polynomial Verin.Verified.Poly
open verin_checking.core.irreducible Verin.Verified.Returned

/-- Replay an actual modular Bézout identity. Extended Euclid only
proposes the cofactors: its output is not trusted. -/
theorem modular_bezout_sound {m : M} (pos : 0 < modulus m) {p q a b : MP}
    {P Q A B : (ZMod (modulus m))[X]}
    (hp : mRep m P p) (hq : mRep m Q q) (ha : mRep m A a) (hb : mRep m B b)
    (sp : p.coefficients.val.length + 65536 ≤ Usize.max)
    (sq : q.coefficients.val.length + 65536 ≤ Usize.max)
    (sl : p.coefficients.val.length + a.coefficients.val.length ≤ Usize.max)
    (sr : q.coefficients.val.length + b.coefficients.val.length ≤ Usize.max)
    (run : Exec) (hr : ready (some run)) :
    verin_checking.core.irreducible.modular_bezout p q a b run
      ⦃ out => out = .Ok true → IsCoprime P Q ⦄ := by
  unfold verin_checking.core.irreducible.modular_bezout
  apply spec_bind (mMultiply p a m pos hp.1 ha.1 sp sl run hr)
  rintro _ ⟨u,rfl,eu,hu,_,valU⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  apply spec_bind (mMultiply q b m pos hq.1 hb.1 sq sr run hr)
  rintro _ ⟨v,rfl,ev,hv,_,valV⟩
  simp only [bind_ok]
  apply spec_bind (mAdd u v m pos eu ev hu hv)
  rintro _ ⟨s,rfl,_,_,_,e⟩
  simp only [bind_ok]
  unfold verin_checking.verin_polynomials.univariate.modular.ModularPolynomial.impl.coefficients
  simp only [bind_ok,alloc.vec.Vec.deref]
  -- The singleton and coefficient tests expose the constant polynomial 1.
  split
  · rename_i len
    step as ⟨c,hc⟩
    intro accepted
    refine ⟨mVal m a,mVal m b,?_⟩
    rw [ha.2.2.2,hb.2.2.2]
    rw [valU,valV,hp.2.2.2,hq.2.2.2,ha.2.2.2,hb.2.2.2] at e
    rw [mul_comm A P,mul_comm B Q,← e]
    unfold mVal
    have size : s.coefficients.val.length = 1 := by
      simpa [Slice.len_val,Slice.length] using congrArg (fun x : Usize => x.val) len
    have one : c = 1#u64 := by simpa using accepted
    have vals : s.coefficients.val = [c] := by
      cases xs : s.coefficients.val with
      | nil => simp [xs] at size
      | cons x tail =>
        have et : tail = [] := by simpa [xs] using size
        subst tail
        simpa [xs] using hc.symm
    rw [vals,one]
    simp [dense,residue,part,atD]
  · simp

private theorem slice_get {α : Type} {xs : Aeneas.Std.Slice α} {i : Usize} {x : α}
    (h : xs.index_usize i = ok x) : ∃ hi : i.val < xs.val.length, xs.val[i.val] = x := by
  unfold Slice.index_usize at h
  rw [Slice.getElem?_Usize_eq] at h
  split at h
  · simp at h
  · rename_i y hy
    simp only [ok.injEq] at h
    subst y
    exact List.getElem?_eq_some_iff.mp hy

private theorem equal_loop {p q : Aeneas.Std.Slice U64} (size : p.val.length = q.val.length) (i : Usize)
    (h : modular_equal_loop p q i = ok true) : p.val.drop i.val = q.val.drop i.val := by
  unfold modular_equal_loop at h
  rw [loop] at h
  simp only [modular_equal_loop.body] at h
  by_cases lt : i < p.len
  · simp only [lt,ite_true,Std.bind_assoc] at h
    obtain ⟨x,hx,h⟩ := splitBind h
    obtain ⟨y,hy,h⟩ := splitBind h
    by_cases eq : x = y
    · subst y
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false,Std.bind_assoc] at h
      obtain ⟨j,hj,h⟩ := splitBind h
      simp only [bind_ok] at h
      have e : j.val = i.val+1 := by
        have add := UScalar.add_equiv i 1#usize
        rw [hj] at add
        exact add.2.1
      obtain ⟨ip,xp⟩ := slice_get hx
      obtain ⟨iq,xq⟩ := slice_get hy
      rw [List.drop_eq_getElem_cons ip,List.drop_eq_getElem_cons iq,xp,xq,← e]
      exact congrArg (List.cons x) (equal_loop size j (by unfold modular_equal_loop; exact h))
    · simp [eq] at h
  · have ge : p.val.length ≤ i.val := by scalar_tac
    rw [List.drop_eq_nil_of_le ge,List.drop_eq_nil_of_le (by omega)]
termination_by p.val.length - i.val

decreasing_by omega

private theorem modular_equal_sound {p q : MP} (h : modular_equal p q = ok true) :
    mVal m p = mVal m q := by
  unfold modular_equal verin_checking.verin_polynomials.univariate.modular.ModularPolynomial.impl.coefficients at h
  simp only [bind_ok,alloc.vec.Vec.deref] at h
  split at h
  · simp at h
  · rename_i notNe
    have size : p.coefficients.val.length = q.coefficients.val.length := by simpa using notNe
    have entries := equal_loop (by simpa using size) 0#usize h
    have coeffs : p.coefficients.val = q.coefficients.val := by simpa using entries
    unfold mVal
    rw [coeffs]

/-- Division only proposes a quotient and remainder. Acceptance proves the
congruence by replaying the two products, the sum, and every coefficient. -/
theorem modular_reduction_sound {m : M} (pos : 0 < modulus m) {a b f q r : MP}
    {A B F Q R : (ZMod (modulus m))[X]}
    (ha : mRep m A a) (hb : mRep m B b) (hf : mRep m F f) (hq : mRep m Q q) (hr : mRep m R r)
    (sa : a.coefficients.val.length + 65536 ≤ Usize.max)
    (sf : f.coefficients.val.length + 65536 ≤ Usize.max)
    (sl : a.coefficients.val.length + b.coefficients.val.length ≤ Usize.max)
    (sr : f.coefficients.val.length + q.coefficients.val.length ≤ Usize.max)
    (run : Exec) (readyRun : ready (some run))
    (h : modular_reduction a b f q r run = ok (.Ok true)) : F ∣ A*B-R := by
  simp only [modular_reduction,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨p,hp,h⟩ := Checking.passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  simp only [bind_ok] at h
  obtain ⟨u,hu,h⟩ := Checking.passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  simp only [bind_ok] at h
  obtain ⟨s,hs,h⟩ := Checking.passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  simp only [bind_ok] at h
  obtain ⟨yes,heq,h⟩ := splitBind h
  have truth : yes = true := by simpa using h
  subst yes
  obtain ⟨_,ep,_,_,_,product⟩ := post (mMultiply a b m pos ha.1 hb.1 sa sl run readyRun) hp
  cases ep
  obtain ⟨_,eu,um,ufits,_,multiple⟩ := post (mMultiply f q m pos hf.1 hq.1 sf sr run readyRun) hu
  cases eu
  obtain ⟨_,es,_,_,_,sum⟩ := post (mAdd u r m pos um hr.1 ufits hr.2.1) hs
  cases es
  have eq := modular_equal_sound (m := m) heq
  rw [product,sum,multiple,ha.2.2.2,hb.2.2.2,hf.2.2.2,hq.2.2.2,hr.2.2.2] at eq
  exact ⟨Q, by rw [eq,add_sub_cancel_right]⟩

/-- The Zassenhaus separability test proves that the reduced polynomial
has no repeated root. Neither the cofactor search nor the prime-field
assumption is needed to verify the Bézout computation itself. -/
theorem modular_separable_sound {m : M} (pos : 0 < modulus m) {f d a b : MP}
    {F A B : (ZMod (modulus m))[X]} (hf : mRep m F f)
    (ha : mRep m A a) (hb : mRep m B b)
    (der : verin_polynomials.univariate.modular.arithmetic.ModularPolynomial.derivative f = ok d)
    (sf : f.coefficients.val.length + 65536 ≤ Usize.max)
    (sd : d.coefficients.val.length + 65536 ≤ Usize.max)
    (sl : f.coefficients.val.length + a.coefficients.val.length ≤ Usize.max)
    (sr : d.coefficients.val.length + b.coefficients.val.length ≤ Usize.max)
    (run : Exec) (hr : ready (some run))
    (unit : modular_bezout f d a b run = ok (.Ok true)) : F.Separable := by
  have hd := post (mDerivative f m pos hf.1) der
  rw [hf.2.2.2] at hd
  exact post (modular_bezout_sound pos hf hd ha hb sf sd sl sr run hr) unit rfl

/-- The Frobenius test uses the extracted difference and Bézout replay;
a witnessed congruence for the reduced power suffices for the exact one. -/
theorem modular_frobenius_test_sound {m : M} (pos : 0 < modulus m) {f r x d a b : MP}
    {F R X' A B U : (ZMod (modulus m))[X]}
    (hf : mRep m F f) (hr : mRep m R r) (hx : mRep m X' x)
    (ha : mRep m A a) (hb : mRep m B b) (congruence : F ∣ U-R)
    (diff : verin_polynomials.univariate.modular.arithmetic.ModularPolynomial.subtract r x = ok (.Ok d))
    (sf : f.coefficients.val.length + 65536 ≤ Usize.max)
    (sd : d.coefficients.val.length + 65536 ≤ Usize.max)
    (sl : f.coefficients.val.length + a.coefficients.val.length ≤ Usize.max)
    (sr : d.coefficients.val.length + b.coefficients.val.length ≤ Usize.max)
    (run : Exec) (readyRun : ready (some run))
    (unit : modular_bezout f d a b run = ok (.Ok true)) : IsCoprime F (U-X') := by
  obtain ⟨_,eq,hd⟩ := post (mSubtract r x m pos hr.1 hx.1 hr.2.1 hx.2.1) diff
  cases eq
  rw [hr.2.2.2,hx.2.2.2] at hd
  exact frobenius_lift_bezout congruence
    (post (modular_bezout_sound pos hf hd ha hb sf sd sl sr run readyRun) unit rfl)

end Verin.Verified.Checking.Structure
