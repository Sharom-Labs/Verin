module
public import Verin.Verified.Checking.Identity.Arithmetic

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.identity
open verin_polynomials.multivariate
namespace Verin.Verified.Checking.Identity
open Poly (Exec)
open Poly.Multivariate Returned
variable {n : ℕ} {o : Order} {run : Exec}
variable {a b c d z : GaussianPolynomial}

private theorem overReal (ha : Valid n o a) {x : QS} (hx : Good n o x)
    (h : GaussianPolynomial.over_real a x run = ok (.Ok z)) :
    Valid n o z ∧ extend (qValue n x) ≠ 0 ∧ poly n a = poly n z * extend (qValue n x) := by
  simp only [GaussianPolynomial.over_real,zeroTest hx,bind_ok,decide_eq_true_eq,
    core.result.Result.Insts.CoreOpsTry.branch] at h
  split at h
  · simp at h
  rename_i nz
  pair_return r,hr from h
  pair_return i,hi from h
  simp at h; subst z
  obtain ⟨vr,er⟩ := qExactDivision n o _ _ run ha.1 hx nz _ hr
  obtain ⟨vi,ei⟩ := qExactDivision n o _ _ run ha.2 hx nz _ hi
  exact ⟨⟨vr,vi⟩,extend_ne nz,by unfold poly; rw [er,ei,combine_scale]⟩

set_option maxHeartbeats 1200000 in
theorem divideExact (ha : Valid n o a) (hb : Valid n o b)
    (h : GaussianPolynomial.divide_exact a b run = ok (.Ok z)) :
    Valid n o z ∧ poly n b ≠ 0 ∧ poly n a = poly n z * poly n b := by
  simp only [GaussianPolynomial.divide_exact,zeroTest hb.2,bind_ok,decide_eq_true_eq,
    core.result.Result.Insts.CoreOpsTry.branch] at h
  split at h
  · rename_i e; simpa [poly,combine,e] using overReal ha hb.1 h
  pair_return cc,hcc from h
  pair_return dd,hdd from h
  pair_return norm,hn from h
  pair_return ac,hac from h
  pair_return bd,hbd from h
  pair_return bc,hbc from h
  pair_return ad,had from h
  pair_return r,hr from h
  pair_return i,hi from h
  obtain ⟨vcc,ecc⟩ := unpack (checkedProduct hb.1 hb.1 hcc)
  obtain ⟨vdd,edd⟩ := unpack (checkedProduct hb.2 hb.2 hdd)
  obtain ⟨vn,en⟩ := unpack (qAdd n o _ _ run vcc vdd norm hn)
  obtain ⟨vac,eac⟩ := unpack (checkedProduct ha.1 hb.1 hac)
  obtain ⟨vbd,ebd⟩ := unpack (checkedProduct ha.2 hb.2 hbd)
  obtain ⟨vbc,ebc⟩ := unpack (checkedProduct ha.2 hb.1 hbc)
  obtain ⟨vad,ead⟩ := unpack (checkedProduct ha.1 hb.2 had)
  have top := pack (qAdd n o _ _ run vac vbd r hr) (qSubtract n o _ _ run vbc vad i hi)
  obtain ⟨vz,nz,eq⟩ := overReal top.1 vn h
  rw [en,ecc,edd,← norm_eq] at nz eq
  rw [top.2,eac,ebd,ebc,ead,conjugate_mul,← mul_assoc] at eq
  exact ⟨vz,left_ne_zero_of_mul nz,mul_right_cancel₀ (right_ne_zero_of_mul nz) eq⟩
