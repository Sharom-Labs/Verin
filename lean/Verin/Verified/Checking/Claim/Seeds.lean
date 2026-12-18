module
public import Verin.Verified.Checking.Identity.Representation
import all Verin.Verified.Poly.Monomial
import all Verin.Verified.Checking.Gaussian

/-! The extracted rational constructors introduce exactly the requested
    coefficient or indeterminate, for inline and heap exponent storage. -/
@[expose] public noncomputable section
open Aeneas Std Result verin_polynomials.multivariate
namespace Verin.Verified.Checking.Claim
open Poly.Multivariate Returned Identity monomial
open rational.core.MultivariateRationalPolynomial

private theorem mutableView {n : ℕ} {p : M} (hp : validMonomial n p) {s : Aeneas.Std.Slice U32} {back : Aeneas.Std.Slice U32 → M}
    (h : Monomial.exponents_mut p = ok (s,back)) : s.val = exponents p := by
  rcases p with ⟨e⟩
  cases e with
  | Inline live xs =>
    simp only [Monomial.exponents_mut,lift,bind_ok] at h
    obtain ⟨⟨v,b⟩,hv,h⟩ := splitBind h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have le : live.val ≤ 7 := hp.2
    have spec := okOfSpec (Array.index_mut_SliceIndexRangeToUsizeSlice xs _ (by simpa using le)) hv
    simpa [exponents,List.slice] using spec.1
  | Heap xs =>
    simp [Monomial.exponents_mut,lift,alloc.vec.Vec.deref_mut] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [exponents,alloc.vec.Vec.val]

private theorem singlePower {n i : Usize} (lt : i.val < n.val) {p : M}
    (hp : Monomial.zeros n = ok p) {s : Aeneas.Std.Slice U32} {back : Aeneas.Std.Slice U32 → M}
    (h : Monomial.exponents_mut p = ok (s,back)) :
    validMonomial n.val (back (s.set i 1#u32)) ∧
    power n.val (back (s.set i 1#u32)) = Finsupp.single ⟨i.val,lt⟩ 1 := by
  obtain ⟨v,e⟩ := monomialZeros n p hp
  obtain ⟨len,post⟩ := zerosBack hp h
  obtain ⟨valid,ex⟩ := post (s.set i 1#u32) (by simp [Slice.set_val_eq,len])
  refine ⟨valid,Finsupp.ext fun j => ?_⟩
  rw [powerEntry,ex,Slice.set_val_eq]
  by_cases hj : i.val = j.val
  · have eq : j = ⟨i.val,lt⟩ := Fin.ext hj.symm
    subst j; simp [entry,len,lt]
  · have ne : (⟨i.val,lt⟩ : Fin n.val) ≠ j := fun e => hj (congrArg Fin.val e)
    rw [Finsupp.single_eq_of_ne ne.symm]
    simpa [powerEntry,entry,hj,mutableView v h] using DFunLike.congr_fun e j

variable {w i : Usize} {o : Order} {q : Poly.Q} {p : QS}

theorem constantSeed (hq : Normal q) (h : constant w o q = ok p) :
    qRep w.val o (MvPolynomial.C (ratValue q)) p := by
  simp only [constant,isZero q hq,bind_ok,decide_eq_true_eq,Monomial.one] at h
  split at h
  · rename_i z; simp at h; subst p
    simp [qRep,qValue,canonical,sparse,z]
  rename_i nz
  obtain ⟨m,hm,h⟩ := splitBind h
  obtain ⟨v,hv,h⟩ := splitBind h
  simp at h; subst p
  obtain ⟨vm,em⟩ := monomialZeros w m hm
  simp [qRep,qValue,canonical,sparse,pushed hv,vm,em,hq,nz]

theorem variableSeed (h : rational.core.MultivariateRationalPolynomial.variable w o i = ok (some p)) :
    ∃ lt : i.val < w.val, qRep w.val o (MvPolynomial.X ⟨i.val,lt⟩) p := by
  unfold rational.core.MultivariateRationalPolynomial.variable at h
  obtain ⟨r,hr,h⟩ := splitBind h
  cases r with
  | none => simp at h
  | some m =>
    unfold Monomial.variable at hr
    split at hr
    · simp at hr
    have lt : i.val < w.val := by scalar_tac
    obtain ⟨z,hz,hr⟩ := splitBind hr
    obtain ⟨⟨s,b⟩,hs,hr⟩ := splitBind hr
    obtain ⟨t,ht,hr⟩ := splitBind hr
    have len := (zerosBack hz hs).1
    have e := okOfSpec (Slice.update_spec s i 1#u32 (by simp;omega)) ht
    subst t; simp at hr; subst m
    obtain ⟨vm,em⟩ := singlePower lt hz hs
    have one : verin_arithmetic.rational.Rational.ONE = ok oneQ := by
      simp [oneQ,verin_arithmetic.rational.Rational.ONE,verin_arithmetic.integer.Integer.ONE,
        verin_arithmetic.integer.Integer.small]
    simp only [one,bind_ok] at h
    obtain ⟨v,hv,h⟩ := splitBind h
    simp at h; subst p
    refine ⟨lt,?_⟩
    simp [qRep,qValue,canonical,sparse,pushed hv,vm,em,oneQ_b.1,oneQ_v,MvPolynomial.X]
