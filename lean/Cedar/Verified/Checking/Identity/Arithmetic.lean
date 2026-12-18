module
public import Cedar.Verified.Checking.Identity.Representation

@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.identity
open cedar_polynomials.multivariate
namespace Cedar.Verified.Checking.Identity
open Poly (Exec)
open Poly.Multivariate Returned
variable {n : ℕ} {o : Order} {run : Exec}
variable {a b c d z : GaussianPolynomial}

theorem checkedProduct {x y t : QS} (hx : Good n o x) (hy : Good n o y)
    (h : times x y run = ok (.Ok t)) : qRep n o (qValue n x * qValue n y) t := by
  simp only [times,core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return u,hu from h
  pair_return v,hv from h
  obtain ⟨_,_,h⟩ := splitBind h
  split at h <;> simp at h
  subst t; exact qMultiply n o x y run hx hy v hv

theorem add (ha : Valid n o a) (hb : Valid n o b)
    (h : GaussianPolynomial.add a b run = ok (.Ok z)) :
    Represents n o z (poly n a + poly n b) := by
  simp only [GaussianPolynomial.add,core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return r,hr from h
  pair_return i,hi from h
  simp at h; subst z
  have result := pack (qAdd n o _ _ run ha.1 hb.1 r hr) (qAdd n o _ _ run ha.2 hb.2 i hi)
  exact ⟨result.1,by rw [result.2]; simp only [poly,combine,map_add]; ring⟩

theorem subtract (ha : Valid n o a) (hb : Valid n o b)
    (h : GaussianPolynomial.subtract a b run = ok (.Ok z)) :
    Represents n o z (poly n a - poly n b) := by
  simp only [GaussianPolynomial.subtract,core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return r,hr from h
  pair_return i,hi from h
  simp at h; subst z
  have result := pack (qSubtract n o _ _ run ha.1 hb.1 r hr) (qSubtract n o _ _ run ha.2 hb.2 i hi)
  exact ⟨result.1,by rw [result.2]; simp only [poly,combine,map_sub]; ring⟩

theorem scale (ha : Valid n o a) {m : M} {x : Poly.Q} (hm : validMonomial n m) (hx : Normal x)
    (h : GaussianPolynomial.scale a m x run = ok (.Ok z)) :
    Represents n o z (poly n a * extend (MvPolynomial.monomial (power n m) (ratValue x))) := by
  simp only [GaussianPolynomial.scale,core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return r,hr from h
  pair_return i,hi from h
  simp at h; subst z
  have result := pack (qScale n o _ m x run ha.1 hm hx r hr) (qScale n o _ m x run ha.2 hm hx i hi)
  exact ⟨result.1,result.2.trans (combine_scale _ _ _)⟩

set_option maxHeartbeats 800000 in
theorem multiply (ha : Valid n o a) (hb : Valid n o b)
    (h : GaussianPolynomial.multiply a b run = ok (.Ok z)) :
    Represents n o z (poly n a * poly n b) := by
  simp only [GaussianPolynomial.multiply,core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return ac,hac from h
  obtain ⟨vac,eac⟩ := unpack (checkedProduct ha.1 hb.1 hac)
  simp only [zeroTest ha.2,zeroTest hb.2,bind_ok,decide_eq_true_eq,rationalClone] at h
  rw [← ite_and] at h
  split at h
  · rename_i real; simp at h; subst z
    exact ⟨⟨vac,ha.2⟩,by simp [poly,combine,eac,real.1,real.2]⟩
  pair_return bd,hbd from h
  pair_return ad,had from h
  pair_return bc,hbc from h
  pair_return r,hr from h
  pair_return i,hi from h
  simp at h; subst z
  obtain ⟨vbd,ebd⟩ := unpack (checkedProduct ha.2 hb.2 hbd)
  obtain ⟨vad,ead⟩ := unpack (checkedProduct ha.1 hb.2 had)
  obtain ⟨vbc,ebc⟩ := unpack (checkedProduct ha.2 hb.1 hbc)
  have result := pack (qSubtract n o _ _ run vac vbd r hr) (qAdd n o _ _ run vad vbc i hi)
  exact ⟨result.1,by rw [result.2,eac,ebd,ead,ebc,combine_mul]; rfl⟩
