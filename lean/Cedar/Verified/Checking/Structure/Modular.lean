module
public import Cedar.Verified.Poly.ModProduct
public import Cedar.Verified.Poly.ModSum
public import Cedar.Extracted.Checking.Gaussian
import all Cedar.Extracted.Checking.Gaussian

@[expose] public section
namespace Cedar.Verified.Checking.Structure
open Aeneas Std Result WP Polynomial Cedar.Verified.Poly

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
    cedar_checking.core.irreducible.modular_bezout p q a b run
      ⦃ out => out = .Ok true → IsCoprime P Q ⦄ := by
  unfold cedar_checking.core.irreducible.modular_bezout
  apply spec_bind (mMultiply p a m pos hp.1 ha.1 sp sl run hr)
  rintro _ ⟨u,rfl,eu,hu,_,valU⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  apply spec_bind (mMultiply q b m pos hq.1 hb.1 sq sr run hr)
  rintro _ ⟨v,rfl,ev,hv,_,valV⟩
  simp only [bind_ok]
  apply spec_bind (mAdd u v m pos eu ev hu hv)
  rintro _ ⟨s,rfl,_,_,_,e⟩
  simp only [bind_ok]
  unfold cedar_checking.cedar_polynomials.univariate.modular.ModularPolynomial.impl.coefficients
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

end Cedar.Verified.Checking.Structure
