module
public import Cedar.Verified.Checking.Structure.Sparse
import all Cedar.Extracted.Checking.Gaussian
import all Cedar.Verified.Poly.Monomial
import all Cedar.Extracted.Polynomials.Model

@[expose] public noncomputable section
namespace Cedar.Verified.Checking.Structure
open Aeneas Std WP Result cedar_checking.core.structure cedar_checking.core.identity
open cedar_polynomials.multivariate
open Poly (Exec Q)
open cedar_arithmetic integer rational
open Poly.Multivariate Returned Identity

private theorem loweredLoop (x y : Aeneas.Std.Slice U32) (axis i : Usize) (e : U32) (b : Bool)
    (h : lowered_loop x y axis e i b = ok true) :
    b = true ∧ ∀ j : Usize, i.val ≤ j.val → j.val < x.val.length →
      entry y.val j.val = if j = axis then e.val else entry x.val j.val := by
  unfold lowered_loop at h
  rw [loop] at h
  simp only [lowered_loop.body] at h
  by_cases hi : i < x.len
  · by_cases hb : b = true
    · simp only [hi,hb,ite_true,Std.bind_assoc] at h
      obtain ⟨want,hw,h⟩ := splitBind h
      obtain ⟨got,hg,h⟩ := splitBind h
      obtain ⟨next,hn,h⟩ := splitBind h
      simp only [bind_ok] at h
      have hn' := increment hn
      have ih := loweredLoop x y axis next e _ (by unfold lowered_loop; exact h)
      refine ⟨hb, ?_⟩
      intro j ge lt
      by_cases jij : j = i
      · subst j
        have eq : got = want := of_decide_eq_true ih.1
        rw [slice_entry hg,eq]
        by_cases hia : i = axis
        · simpa [hia] using congrArg UScalar.val ((by simpa [hia] using hw : e = want)).symm
        · simpa [hia] using (slice_entry (by simpa [hia] using hw)).symm
      · have ne : j.val ≠ i.val := fun v => jij (UScalar.eq_of_val_eq v)
        exact ih.2 j (by omega) lt
    · simp [hi,hb] at h
  · have ge : x.val.length ≤ i.val := by scalar_tac
    refine ⟨by simpa [hi] using h,fun j le lt => ?_⟩
    omega
termination_by x.val.length - i.val

decreasing_by
  have ilt : i.val < x.val.length := by scalar_tac
  omega

private theorem lowered_power {n : ℕ} {m q : M} {xs ys : Aeneas.Std.Slice U32}
    {axis : Usize} (i : Fin n) (ei : i.val = axis.val) (hm : validMonomial n m)
    (hx : xs.val = exponents m) (hy : ys.val = exponents q) {e : U32}
    (ee : e.val = power n m i - 1) (h : lowered xs ys axis e = ok true) :
    power n q = power n m - Finsupp.single i 1 := by
  simp only [lowered] at h
  split at h
  · simp at h
  ext j
  have hj : j.val < 2^UScalarTy.Usize.numBits := by
    have hi : j.val < xs.val.length := by rw [hx,hm.1]; exact j.isLt
    have hb := xs.len.hmax
    rw [Aeneas.Std.Slice.len_val, Aeneas.Std.Slice.length] at hb
    omega
  let w := Usize.ofNatCore j.val hj
  have ew : w.val = j.val := rfl
  have he := (loweredLoop xs ys axis _ e _ h).2 w (by simp) (by rw [ew,hx,hm.1]; exact j.isLt)
  rw [Finsupp.tsub_apply,powerEntry n q j,powerEntry n m j,← hx,← hy,← ew,he]
  by_cases ji : j = i
  · subst j
    have wa : w = axis := UScalar.eq_of_val_eq (ew.trans ei)
    simp only [wa,ite_true,Finsupp.single_eq_same,ee,powerEntry,← hx,ei]
  · have wa : w ≠ axis := fun eq => ji (Fin.ext (ew.symm.trans (congrArg UScalar.val eq |>.trans ei.symm)))
    simp [wa,Finsupp.single_eq_of_ne ji]

private theorem slice_get {α : Type} {xs : Aeneas.Std.Slice α} {j : Usize} {x : α}
    (h : Aeneas.Std.Slice.index_usize xs j = ok x) :
    ∃ hj : j.val < xs.val.length, xs.val[j.val] = x := by
  unfold Aeneas.Std.Slice.index_usize at h
  rw [Aeneas.Std.Slice.getElem?_Usize_eq] at h
  split at h
  · simp at h
  · rename_i y hy
    simp only [ok.injEq] at h
    subst y
    exact List.getElem?_eq_some_iff.mp hy

private abbrev Terms := Aeneas.Std.Slice (M × Q)
private def termOK (n : ℕ) (t : M × Q) := validMonomial n t.1 ∧ Normal t.2

private theorem derivativeTerm {n : ℕ} (i : Fin n) {axis : Usize} (ei : i.val = axis.val)
    {t : M × Q} {out : Terms} {j k : Usize} {run : Exec}
    (ht : termOK n t) (ho : ∀ t ∈ out.val, termOK n t)
    (h : derivative_term t out axis j run = ok (.Ok (some k))) :
    MvPolynomial.pderiv i (MvPolynomial.monomial (power n t.1) (ratValue t.2)) +
        sparse ratValue n (out.val.drop k.val) = sparse ratValue n (out.val.drop j.val) := by
  rcases t with ⟨m,c⟩
  simp only [derivative_term,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨xs,hxs,h⟩ := splitBind h
  obtain ⟨e,he,h⟩ := splitBind h
  have ev : power n m i = e.val := by rw [powerEntry,ei,← implExponents hxs]; exact slice_entry he
  by_cases ez : e = 0#u32
  · simp only [ez,ite_true,ok.injEq,core.result.Result.Ok.injEq,Option.some.injEq] at h
    subst j
    simp [MvPolynomial.pderiv_monomial,ev,ez]
  simp only [ez,ite_false] at h
  split at h
  · simp at h
  obtain ⟨t,ht',h⟩ := splitBind h
  rcases t with ⟨m',c'⟩
  obtain ⟨ys,hys,h⟩ := splitBind h
  obtain ⟨d,hd,h⟩ := splitBind h
  obtain ⟨b,hb,h⟩ := splitBind h
  cases b
  · simp at h
  simp only [ite_true] at h
  obtain ⟨e',he',h⟩ := splitBind h
  obtain ⟨z,hz,h⟩ := splitBind h
  obtain ⟨r,hr,h⟩ := splitBind h
  obtain ⟨v,hv,h⟩ := passed h (by
    intro e hf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      cedar_polynomials.error.PolynomialError.Insts.CoreConvertFromInterrupt.from] at hf)
  simp only [bind_ok] at h
  obtain ⟨okc,hokc,h⟩ := splitBind h
  cases okc
  · simp at h
  simp only [ite_true] at h
  obtain ⟨k',hk',h⟩ := splitBind h
  simp at h; subst k'
  have hk := increment hk'
  have cv := post (UScalar.hcast_inBounds_spec .I64 e (by scalar_tac)) he'
  have zv := post (from_i64_spec e') hz
  have rv := post (from_integer_spec z zv.1) hr
  have vv := qProductHolds run c r v ht.2 rv.1 hv
  obtain ⟨inb,get⟩ := slice_get ht'
  have hc' := ho (m',c') (by rw [← get]; exact List.getElem_mem _)
  have eqc := (post (rational_eq_spec v c' vv.1 hc'.2) hokc).mp rfl
  have hp := lowered_power i ei ht.1 (implExponents hxs) (implExponents hys)
    (by have ed := UScalar.sub_equiv e 1#u32; rw [hd] at ed; rw [ev]; have hh := ed.2.1; scalar_tac) hb
  rw [List.drop_eq_getElem_cons inb,get,sparse,hk,MvPolynomial.pderiv_monomial,← hp,← eqc,vv.2,rv.2,zv.2,cv,ev]
  push_cast
  rfl

private theorem derivativeLoop {n : ℕ} (i : Fin n) {axis : Usize} (ei : i.val = axis.val)
    (ts out : Terms) (u : Usize) (next : Option Usize) (run : Exec)
    (ht : ∀ t ∈ ts.val, termOK n t) (ho : ∀ t ∈ out.val, termOK n t)
    (h : derivative_terms_loop ts out axis run u next = ok (.Ok true)) :
    ∃ j, next = some j ∧ MvPolynomial.pderiv i (sparse ratValue n (ts.val.drop u.val)) =
      sparse ratValue n (out.val.drop j.val) := by
  unfold derivative_terms_loop at h
  rw [loop] at h
  simp only [derivative_terms_loop.body] at h
  by_cases lt : u < ts.len
  · simp only [lt,ite_true] at h
    have inb : u.val < ts.val.length := by scalar_tac
    cases next with
    | none =>
      simp only [Std.bind_assoc] at h
      obtain ⟨u',hu',h⟩ := splitBind h
      have ep := increment hu'
      simp only [bind_ok] at h
      obtain ⟨_,ne,_⟩ := derivativeLoop i ei ts out u' none run ht ho
        (by unfold derivative_terms_loop; exact h)
      contradiction
    | some j =>
      simp only [Std.bind_assoc] at h
      obtain ⟨t,ht',h⟩ := splitBind h
      obtain ⟨r,hr,h⟩ := splitBind h
      cases r with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok w =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Std.bind_assoc] at h
        obtain ⟨u',hu',h⟩ := splitBind h
        have ep := increment hu'
        obtain ⟨k,eq,e⟩ := derivativeLoop i ei ts out u' w run ht ho
          (by unfold derivative_terms_loop; exact h)
        subst w
        obtain ⟨_,get⟩ := slice_get ht'
        have read := derivativeTerm i ei (ht t (by rw [← get]; exact List.getElem_mem _)) ho hr
        refine ⟨j,rfl,?_⟩
        rw [List.drop_eq_getElem_cons inb,get,← ep]
        rcases t with ⟨m,c⟩
        rw [sparse,map_add,e]
        exact read
  · simp only [lt,ite_false] at h
    have ge : ts.val.length ≤ u.val := by scalar_tac
    rw [List.drop_eq_nil_of_le ge]
    cases next with
    | none => simp at h
    | some j =>
      have e : j.val = out.val.length := by simp at h; scalar_tac
      exact ⟨j,rfl,by simp [sparse,e]⟩
termination_by ts.val.length - u.val

decreasing_by all_goals omega

private theorem derivative_q {n : ℕ} {o : Order} {p q : QS} {i : Fin n} {axis : Usize}
    (ei : i.val = axis.val) (hp : Good n o p) (hq : Good n o q) {run : Exec}
    (h : derivative_terms p.terms.deref q.terms.deref axis run = ok (.Ok true)) :
    MvPolynomial.pderiv i (qValue n p) = qValue n q := by
  have good (r : QS) (hr : Good n o r) : ∀ t ∈ r.terms.deref.val, termOK n t := by
    intro t ht
    have h := hr.2.2.1.1 t (by simpa [alloc.vec.Vec.deref,alloc.vec.Vec.val] using ht)
    exact ⟨h.1,h.2.1⟩
  obtain ⟨j,eq,e⟩ := derivativeLoop i ei _ _ 0#usize (some 0#usize) run (good p hp) (good q hq) h
  cases eq
  simpa [qValue,alloc.vec.Vec.deref,alloc.vec.Vec.val] using e

theorem partial_sound {n : ℕ} {o : Order} {p q : GaussianPolynomial} {axis : Usize}
    (hp : Valid n o p) (hq : Valid n o q) {run : Exec}
    (h : cedar_checking.core.structure.partial p q axis run = ok (.Ok true)) :
    ∃ i : Fin n, i.val = axis.val ∧ MvPolynomial.pderiv i (poly n p) = poly n q := by
  simp only [cedar_checking.core.structure.partial,
    cedar_checking.cedar_polynomials.multivariate.rational.MultivariateRationalPolynomial.impl.variable_count,
    cedar_checking.cedar_polynomials.multivariate.rational.MultivariateRationalPolynomial.impl.terms,
    bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at h
  split at h
  · simp at h
  rename_i ha
  split at h
  · simp at h
  have hlt : axis.val < n := by have wn := hp.1.1; scalar_tac
  let i : Fin n := ⟨axis.val,hlt⟩
  pair_return a,ha' from h
  cases a
  · simp at h
  simp only [ite_true] at h
  pair_return b,hb from h
  simp at h; subst b
  have er := derivative_q (i := i) rfl hp.1 hq.1 ha'
  have ei := derivative_q (i := i) rfl hp.2 hq.2 hb
  refine ⟨i,rfl,?_⟩
  simp only [poly,Identity.combine,map_add,MvPolynomial.pderiv_C_mul,extend]
  rw [MvPolynomial.pderiv_map,MvPolynomial.pderiv_map,er,ei]

end Cedar.Verified.Checking.Structure
