module
public import Verin.Verified.Poly.MergeSuccess
import all Verin.Verified.Poly.MonomialSuccess

/-! Each row costs at most the sum of the two input widths. Accumulating
    a row can add one more limb. The term budget counts all pairs, even
    if their powers coincide or their contributions cancel. -/
public section
namespace Verin.Verified.Poly.Multivariate
open Aeneas Std Result WP ControlFlow verin_polynomials.multivariate

private theorem walk {A B : Type} (size : Usize) (inv : Nat → A → Prop) (finish : A → B)
    (body : A × Usize → Result (ControlFlow (A × Usize) B))
    (advance : ∀ (v : A) (i : Usize), inv i.val v → i < size →
      ∃ w j, body (v,i) = ok (.cont (w,j)) ∧ j.val = i.val+1 ∧ inv j.val w)
    (stop : ∀ v, body (v,size) = ok (.done (finish v)))
    (v : A) (i : Usize) (hi : i.val ≤ size.val) (h : inv i.val v) :
    ∃ w, loop body (v,i) = ok (finish w) ∧ inv size.val w := by
  rw [loop]
  by_cases more : i < size
  · obtain ⟨w,j,e,ej,hw⟩ := advance v i h more
    simp only [e,bind_ok]
    exact walk size inv finish body advance stop w j (by scalar_tac) hw
  · have : i = size := by scalar_tac
    subst i; exact ⟨v,by simp [stop],h⟩
termination_by size.val-i.val
decreasing_by scalar_tac

private theorem countOk {n : Nat} {m : M} (hm : validMonomial n m) {k : Usize} (e : k.val = n) :
    monomial.Monomial.variable_count m = ok k := by
  obtain ⟨l,h,lm⟩ := access hm
  simp only [monomial.Monomial.variable_count,h,bind_ok,ok.injEq]; scalar_tac

theorem zScaleSuccess {n a b : Nat} {o : Order} {x : ZS} {m : M} {c : Z}
    (hx : zRep n o (zValue n x) x) (fx : FitsTerms (ZB a) x.terms.val)
    (hm : validMonomial n m) (hc : ZB b c) (cap : workspace (a+b))
    (fit : ∀ t ∈ x.terms.val, ∀ i, power n t.1 i + power n m i ≤ 2^32-1)
    (run : Exec) (hr : ready (some run)) :
    integer.core.MultivariateIntegerPolynomial.multiply_by_term x m c run ⦃ success fun p =>
      zRep n o (zValue n x * MvPolynomial.monomial (power n m) (value c)) p ∧
      p.terms.val.length ≤ x.terms.val.length ∧ FitsTerms (ZB (a+b)) p.terms.val ⦄ := by
  suffices ∃ p, integer.core.MultivariateIntegerPolynomial.multiply_by_term x m c run = ok (.Ok p) ∧
      p.terms.val.length ≤ x.terms.val.length ∧ FitsTerms (ZB (a+b)) p.terms.val by
    obtain ⟨p,h,sz,f⟩ := this
    rw [h,spec_ok]; exact ⟨p,rfl,zScale n o x m c run hx hm hc.1 p h,sz,f⟩
  simp only [integer.core.MultivariateIntegerPolynomial.multiply_by_term,countOk hm hx.1,bind_ok,bne_self_eq_false,
    Bool.false_eq_true,ite_false,zero_eq c hc.1]
  split
  · simp [integer.core.MultivariateIntegerPolynomial.with_terms,FitsTerms]
  let inv := fun (j : Nat) (v : Vec (M × Z)) => v.val.length = j ∧ FitsTerms (ZB (a+b)) v.val
  have stepRow : ∀ (v : Vec (M × Z)) (i : Usize), inv i.val v → i < x.terms.len →
      ∃ w j, integer.core.MultivariateIntegerPolynomial.multiply_by_term_loop.body x.variable_count x.order x.terms m c run v i =
        ok (.cont (w,j)) ∧ j.val = i.val+1 ∧ inv j.val w := by
    rintro v i ⟨len,bv⟩ hi
    have il : i.val < x.terms.val.length := by scalar_tac
    have mem := List.getElem_mem il
    obtain ⟨_,hp,y,rfl,_⟩ := returns (monomialMultiplySuccess (hx.2.2.1.1 _ mem).1 hm (fit _ mem))
    obtain ⟨_,ht,d,rfl,fd,_⟩ := returns (zTimes (fx _ mem) hc run hr cap)
    obtain ⟨w,hw,_,fw⟩ := pushFits (by show v.val.length < Usize.max; scalar_tac) bv (y,d) fd
    obtain ⟨j,hj,ej⟩ := advanceIndex i x.terms.len hi
    refine ⟨w,j,?_,ej,by simp [pushed hw,len,ej],fw⟩
    simp only [integer.core.MultivariateIntegerPolynomial.multiply_by_term_loop.body,hi,ite_true,vecReadOk x.terms i il,
      bind_ok,uncurry,hp,ht,core.result.Result.Insts.CoreOpsTry.branch,hw,hj]
  obtain ⟨w,hw,sz,fw⟩ := walk x.terms.len inv (fun v => core.result.Result.Ok {x with terms := v})
    (fun p => integer.core.MultivariateIntegerPolynomial.multiply_by_term_loop.body x.variable_count x.order x.terms m c run p.1 p.2)
    stepRow (by intro; simp [integer.core.MultivariateIntegerPolynomial.multiply_by_term_loop.body,integer.core.MultivariateIntegerPolynomial.with_terms])
    (alloc.vec.Vec.with_capacity _ x.terms.len) 0#usize (by simp)
    (by simp [inv,FitsTerms,alloc.vec.Vec.with_capacity])
  exact ⟨_,hw,sz.le,fw⟩

theorem qScaleSuccess {n a b : Nat} {o : Order} {x : QS} {m : M} {c : Q}
    (hx : qRep n o (qValue n x) x) (fx : FitsTerms (QB a) x.terms.val)
    (hm : validMonomial n m) (hc : QB b c) (cap : workspace (a+b))
    (fit : ∀ t ∈ x.terms.val, ∀ i, power n t.1 i + power n m i ≤ 2^32-1)
    (run : Exec) (hr : ready (some run)) :
    rational.core.MultivariateRationalPolynomial.multiply_by_term x m c run ⦃ success fun p =>
      qRep n o (qValue n x * MvPolynomial.monomial (power n m) (ratValue c)) p ∧
      p.terms.val.length ≤ x.terms.val.length ∧ FitsTerms (QB (a+b)) p.terms.val ⦄ := by
  suffices ∃ p, rational.core.MultivariateRationalPolynomial.multiply_by_term x m c run = ok (.Ok p) ∧
      p.terms.val.length ≤ x.terms.val.length ∧ FitsTerms (QB (a+b)) p.terms.val by
    obtain ⟨p,h,sz,f⟩ := this
    rw [h,spec_ok]; exact ⟨p,rfl,qScale n o x m c run hx hm hc.1 p h,sz,f⟩
  simp only [rational.core.MultivariateRationalPolynomial.multiply_by_term,countOk hm hx.1,bind_ok,bne_self_eq_false,
    Bool.false_eq_true,ite_false,qzero c hc.1]
  split
  · simp [rational.core.MultivariateRationalPolynomial.with_terms,FitsTerms]
  let inv := fun (j : Nat) (v : Vec (M × Q)) => v.val.length = j ∧ FitsTerms (QB (a+b)) v.val
  have stepRow : ∀ (v : Vec (M × Q)) (i : Usize), inv i.val v → i < x.terms.len →
      ∃ w j, rational.core.MultivariateRationalPolynomial.multiply_by_term_loop.body x.variable_count x.order x.terms m c run v i =
        ok (.cont (w,j)) ∧ j.val = i.val+1 ∧ inv j.val w := by
    rintro v i ⟨len,bv⟩ hi
    have il : i.val < x.terms.val.length := by scalar_tac
    have mem := List.getElem_mem il
    obtain ⟨_,hp,y,rfl,_⟩ := returns (monomialMultiplySuccess (hx.2.2.1.1 _ mem).1 hm (fit _ mem))
    obtain ⟨_,ht,d,rfl,fd,_⟩ := returns (qTimes (fx _ mem) hc run hr cap)
    obtain ⟨w,hw,_,fw⟩ := pushFits (by show v.val.length < Usize.max; scalar_tac) bv (y,d) fd
    obtain ⟨j,hj,ej⟩ := advanceIndex i x.terms.len hi
    refine ⟨w,j,?_,ej,by simp [pushed hw,len,ej],fw⟩
    simp only [rational.core.MultivariateRationalPolynomial.multiply_by_term_loop.body,hi,ite_true,vecReadOk x.terms i il,
      bind_ok,uncurry,hp,ht,core.result.Result.Insts.CoreOpsTry.branch,hw,hj]
  obtain ⟨w,hw,sz,fw⟩ := walk x.terms.len inv (fun v => core.result.Result.Ok {x with terms := v})
    (fun p => rational.core.MultivariateRationalPolynomial.multiply_by_term_loop.body x.variable_count x.order x.terms m c run p.1 p.2)
    stepRow (by intro; simp [rational.core.MultivariateRationalPolynomial.multiply_by_term_loop.body,rational.core.MultivariateRationalPolynomial.with_terms])
    (alloc.vec.Vec.with_capacity _ x.terms.len) 0#usize (by simp)
    (by simp [inv,FitsTerms,alloc.vec.Vec.with_capacity])
  exact ⟨_,hw,sz.le,fw⟩

set_option maxHeartbeats 600000 in
theorem zMultiplySuccess {n a b : Nat} {o : Order} {x y : ZS} (arity : n ≤ 2^32)
    (hx : zRep n o (zValue n x) x) (hy : zRep n o (zValue n y) y)
    (fx : FitsTerms (ZB a) x.terms.val) (fy : FitsTerms (ZB b) y.terms.val)
    (cap : workspace (rowCost b a x.terms.val.length))
    (size : x.terms.val.length * y.terms.val.length ≤ Usize.max)
    (fit : ∀ t ∈ x.terms.val, ∀ u ∈ y.terms.val, ∀ i, power n u.1 i + power n t.1 i ≤ 2^32-1)
    (run : Exec) (hr : ready (some run)) :
    integer.core.MultivariateIntegerPolynomial.multiply_schoolbook x y run ⦃ success fun p =>
      zRep n o (zValue n x * zValue n y) p ∧ p.terms.val.length ≤ x.terms.val.length * y.terms.val.length ∧
      FitsTerms (ZB (rowCost b a x.terms.val.length)) p.terms.val ⦄ := by
  have check : verin_arithmetic.verin_execution.run.Run.check run = ok (.Ok ()) := hr
  let inv := fun (j : Nat) (v : ZS) => zRep n o (zValue n v) v ∧
    v.terms.val.length ≤ j * y.terms.val.length ∧ FitsTerms (ZB (rowCost b a j)) v.terms.val
  have stepRow : ∀ (v : ZS) (i : Usize), inv i.val v → i < x.terms.len →
      ∃ w j, integer.core.MultivariateIntegerPolynomial.multiply_schoolbook_loop.body x y run v i =
        ok (.cont (w,j)) ∧ j.val = i.val+1 ∧ inv j.val w := by
    rintro v i ⟨rep,len,bv⟩ hi
    have il : i.val < x.terms.val.length := by scalar_tac
    have mem := List.getElem_mem il
    have budget := cap.down (rowMono b a il)
    rw [rowNext] at budget
    obtain ⟨_,hs,p,rfl,pr,ps,pf⟩ := returns (zScaleSuccess hy fy (hx.2.2.1.1 _ mem).1 (fx _ mem)
      (budget.down (by omega)) (fit _ mem) run hr)
    have sz := (Nat.mul_le_mul_right y.terms.val.length il).trans size
    rw [Nat.succ_mul] at sz
    obtain ⟨_,ha,w,rfl,wr,ws,wf⟩ := returns (zAddSuccess arity rep
      (show zRep n o (zValue n p) p from ⟨pr.1,pr.2.1,pr.2.2.1,rfl⟩) bv pf budget (by omega))
    obtain ⟨j,hj,ej⟩ := advanceIndex _ _ hi
    refine ⟨w,j,?_,ej,⟨wr.1,wr.2.1,wr.2.2.1,rfl⟩,by rw [ej,Nat.succ_mul]; omega,by rw [ej,rowNext]; exact wf⟩
    simp only [integer.core.MultivariateIntegerPolynomial.multiply_schoolbook_loop.body,hi,ite_true,vecReadOk x.terms i il,
      bind_ok,integer.core.schoolbook_row,check,core.result.Result.Insts.CoreOpsTry.branch,uncurry,hs,ha,hj]
  obtain ⟨w,hw,_,sz,fw⟩ := walk x.terms.len inv (fun v => core.result.Result.Ok v)
    (fun p => integer.core.MultivariateIntegerPolynomial.multiply_schoolbook_loop.body x y run p.1 p.2)
    stepRow (by intro; simp [integer.core.MultivariateIntegerPolynomial.multiply_schoolbook_loop.body])
    {x with terms := alloc.vec.Vec.new _} 0#usize (by simp)
    (by simp [inv,zRep,hx.1,hx.2.1,canonical,FitsTerms])
  have h : integer.core.MultivariateIntegerPolynomial.multiply_schoolbook x y run = ok (.Ok w) := by
    simp only [integer.core.MultivariateIntegerPolynomial.multiply_schoolbook,zRing hx hy,check,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,integer.core.MultivariateIntegerPolynomial.with_terms]
    exact hw
  rw [h,spec_ok]; exact ⟨w,rfl,zMultiply n o x y run hx hy w h,sz,fw⟩

set_option maxHeartbeats 600000 in
theorem qMultiplySuccess {n a b : Nat} {o : Order} {x y : QS} (arity : n ≤ 2^32)
    (hx : qRep n o (qValue n x) x) (hy : qRep n o (qValue n y) y)
    (fx : FitsTerms (QB a) x.terms.val) (fy : FitsTerms (QB b) y.terms.val)
    (cap : workspace (rowCost b a x.terms.val.length))
    (size : x.terms.val.length * y.terms.val.length ≤ Usize.max)
    (fit : ∀ t ∈ x.terms.val, ∀ u ∈ y.terms.val, ∀ i, power n u.1 i + power n t.1 i ≤ 2^32-1)
    (run : Exec) (hr : ready (some run)) :
    rational.core.MultivariateRationalPolynomial.multiply_schoolbook x y run ⦃ success fun p =>
      qRep n o (qValue n x * qValue n y) p ∧ p.terms.val.length ≤ x.terms.val.length * y.terms.val.length ∧
      FitsTerms (QB (rowCost b a x.terms.val.length)) p.terms.val ⦄ := by
  have check : verin_arithmetic.verin_execution.run.Run.check run = ok (.Ok ()) := hr
  let inv := fun (j : Nat) (v : QS) => qRep n o (qValue n v) v ∧
    v.terms.val.length ≤ j * y.terms.val.length ∧ FitsTerms (QB (rowCost b a j)) v.terms.val
  have stepRow : ∀ (v : QS) (i : Usize), inv i.val v → i < x.terms.len →
      ∃ w j, rational.core.MultivariateRationalPolynomial.multiply_schoolbook_loop.body x y run v i =
        ok (.cont (w,j)) ∧ j.val = i.val+1 ∧ inv j.val w := by
    rintro v i ⟨rep,len,bv⟩ hi
    have il : i.val < x.terms.val.length := by scalar_tac
    have mem := List.getElem_mem il
    have budget := cap.down (rowMono b a il)
    rw [rowNext] at budget
    obtain ⟨_,hs,p,rfl,pr,ps,pf⟩ := returns (qScaleSuccess hy fy (hx.2.2.1.1 _ mem).1 (fx _ mem)
      (budget.down (by omega)) (fit _ mem) run hr)
    have sz := (Nat.mul_le_mul_right y.terms.val.length il).trans size
    rw [Nat.succ_mul] at sz
    obtain ⟨_,ha,w,rfl,wr,ws,wf⟩ := returns (qAddSuccess arity rep
      (show qRep n o (qValue n p) p from ⟨pr.1,pr.2.1,pr.2.2.1,rfl⟩) bv pf budget (by omega) run hr)
    obtain ⟨j,hj,ej⟩ := advanceIndex _ _ hi
    refine ⟨w,j,?_,ej,⟨wr.1,wr.2.1,wr.2.2.1,rfl⟩,by rw [ej,Nat.succ_mul]; omega,by rw [ej,rowNext]; exact wf⟩
    simp only [rational.core.MultivariateRationalPolynomial.multiply_schoolbook_loop.body,hi,ite_true,vecReadOk x.terms i il,
      bind_ok,rational.core.schoolbook_row,check,core.result.Result.Insts.CoreOpsTry.branch,uncurry,hs,ha,hj]
  obtain ⟨w,hw,_,sz,fw⟩ := walk x.terms.len inv (fun v => core.result.Result.Ok v)
    (fun p => rational.core.MultivariateRationalPolynomial.multiply_schoolbook_loop.body x y run p.1 p.2)
    stepRow (by intro; simp [rational.core.MultivariateRationalPolynomial.multiply_schoolbook_loop.body])
    {x with terms := alloc.vec.Vec.new _} 0#usize (by simp)
    (by simp [inv,qRep,hx.1,hx.2.1,canonical,FitsTerms])
  have h : rational.core.MultivariateRationalPolynomial.multiply_schoolbook x y run = ok (.Ok w) := by
    simp only [rational.core.MultivariateRationalPolynomial.multiply_schoolbook,qRing hx hy,check,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,rational.core.MultivariateRationalPolynomial.with_terms]
    exact hw
  rw [h,spec_ok]; exact ⟨w,rfl,qMultiply n o x y run hx hy w h,sz,fw⟩

end Verin.Verified.Poly.Multivariate
