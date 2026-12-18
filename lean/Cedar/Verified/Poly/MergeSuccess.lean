module
public import Cedar.Verified.Poly.MergeProgress
public section
namespace Cedar.Verified.Poly.Multivariate
open Aeneas Std Result WP ControlFlow cedar_polynomials.multivariate

private theorem zRight {a b : Nat} (s : Bool) (x : Z) (hx : ZB b x) :
    ∃ y, (if s then cedar_arithmetic.integer.Integer.negate x else cedar_arithmetic.integer.Integer.Insts.CoreCloneClone.clone x) = ok y ∧ ZB (a+b+1) y := by
  cases s
  · exact ⟨x,integer_clone _,zGrow hx (by omega)⟩
  · obtain ⟨y,h,ny,e⟩ := returns (negate_spec x hx.1)
    exact ⟨y,h,ny,(limbs_mono (y := x) ny (by rw [e,Int.natAbs_neg])).trans (hx.2.trans (by omega))⟩

set_option maxHeartbeats 1000000 in
private theorem zMerge {n a b : Nat} (arity : n ≤ 2^32) (s : Bool) (o : Order)
    (L R : Aeneas.Std.Slice (M × Z)) (ml : ∀ t ∈ L.val, validMonomial n t.1)
    (mr : ∀ t ∈ R.val, validMonomial n t.1) (fl : FitsTerms (ZB a) L.val) (fr : FitsTerms (ZB b) R.val)
    (cap : workspace (a+b+1)) (size : L.val.length+R.val.length ≤ Usize.max) :
    ∃ w, integer.core.merge L R s o = ok w ∧ w.val.length ≤ L.val.length+R.val.length ∧
      FitsTerms (ZB (a+b+1)) w.val := by
  obtain ⟨sz,hs⟩ := roomAdd L.len R.len size
  unfold integer.core.merge
  simp only [hs,bind_ok]
  refine mergeWalk L.val.length R.val.length (ZB (a+b+1)) id
    (fun p => integer.core.merge_loop.body L R s o p.1 p.2.1 p.2.2) ?_ ?_
    (alloc.vec.Vec.with_capacity _ sz) 0#usize 0#usize (by simp) (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) (by simp [FitsTerms,alloc.vec.Vec.with_capacity])
  · intro v i j hi hj len fit more
    have room : v.val.length < Usize.max := by omega
    obtain ⟨c,hc,il,jr⟩ := pickOk arity L R i j o hi hj more ml mr
    have go : i < L.len ∨ j < R.len := by scalar_tac
    unfold pick at hc
    simp only [integer.core.merge_loop.body,← ite_or,go,ite_true,hc,bind_ok]
    cases c with
    | lt =>
      have lj := jr (by decide)
      obtain ⟨l,hl,el⟩ := advanceIndex j R.len (by scalar_tac)
      obtain ⟨y,hy,fy⟩ := zRight (a := a) s _ (fr _ (List.getElem_mem lj))
      obtain ⟨w,hw,sw,fw⟩ := pushFits room fit (R.val[j.val].1,y) fy
      refine ⟨w,i,l,?_,hi,by omega,by omega,sw,fw⟩
      simp only [sliceGet R j lj,bind_ok,uncurry,hy,monomialClone,hw,hl]
    | gt =>
      have li := il (by decide)
      obtain ⟨k,hk,ek⟩ := advanceIndex i L.len (by scalar_tac)
      obtain ⟨w,hw,sw,fw⟩ := pushFits room fit L.val[i.val] (zGrow (fl _ (List.getElem_mem li)) (by omega))
      refine ⟨w,k,j,?_,by omega,hj,by omega,sw,fw⟩
      simp only [sliceGet L i li,bind_ok,termClone,hw,hk]
    | eq =>
      have li := il (by decide)
      have lj := jr (by decide)
      obtain ⟨k,hk,ek⟩ := advanceIndex i L.len (by scalar_tac)
      obtain ⟨l,hl,el⟩ := advanceIndex j R.len (by scalar_tac)
      have fx := fl _ (List.getElem_mem li)
      have fy := fr _ (List.getElem_mem lj)
      let x := L.val[i.val].2
      let y := R.val[j.val].2
      have comb : ∃ z, (if s then cedar_arithmetic.integer.arithmetic.Integer.subtract x y
          else cedar_arithmetic.integer.arithmetic.Integer.add x y) = ok z ∧ ZB (a+b+1) z := by
        cases s
        · obtain ⟨z,h,f,_⟩ := returns (zPlus fx fy cap); exact ⟨z,h,f⟩
        · obtain ⟨z,h,f,_⟩ := returns (zMinus fx fy cap); exact ⟨z,h,f⟩
      obtain ⟨z,hz,fz⟩ := comb; dsimp only [x,y] at hz
      simp only [sliceGet L i li,sliceGet R j lj,bind_ok,uncurry,hz,zero_eq _ fz.1,monomialClone,hk,hl]
      split
      · exact ⟨v,k,l,by simp,by omega,by omega,by omega,by omega,fit⟩
      · obtain ⟨w,hw,sw,fw⟩ := pushFits room fit (L.val[i.val].1,z) fz
        exact ⟨w,k,l,by simp [hw],by omega,by omega,by omega,sw,fw⟩
  · intro v i j hi hj
    simp only [integer.core.merge_loop.body,show ¬ i < L.len by scalar_tac,show ¬ j < R.len by scalar_tac,ite_false]
    rfl

private theorem qRight {a b : Nat} (s : Bool) (x : Q) (hx : QB b x) :
    ∃ y, (if s then cedar_arithmetic.rational.Rational.negate x else cedar_arithmetic.rational.Rational.Insts.CoreCloneClone.clone x) = ok y ∧ QB (a+b+1) y := by
  cases s
  · exact ⟨x,qclone _,qGrow hx (by omega)⟩
  · obtain ⟨y,h,⟨ny,_⟩,le⟩ := returns (rational_negate_spec x hx.1)
    exact ⟨y,h,ny,le.trans (hx.2.trans (by omega))⟩

set_option maxHeartbeats 1000000 in
private theorem qMerge {n a b : Nat} (arity : n ≤ 2^32) (s : Bool) (o : Order)
    (L R : Aeneas.Std.Slice (M × Q)) (ml : ∀ t ∈ L.val, validMonomial n t.1)
    (mr : ∀ t ∈ R.val, validMonomial n t.1) (fl : FitsTerms (QB a) L.val) (fr : FitsTerms (QB b) R.val)
    (cap : workspace (a+b+1)) (size : L.val.length+R.val.length ≤ Usize.max) (run : Exec) (hr : ready (some run)) :
    ∃ w, rational.core.merge L R s o run = ok (.Ok w) ∧ w.val.length ≤ L.val.length+R.val.length ∧
      FitsTerms (QB (a+b+1)) w.val := by
  obtain ⟨sz,hs⟩ := roomAdd L.len R.len size
  unfold rational.core.merge
  simp only [hs,bind_ok]
  refine mergeWalk L.val.length R.val.length (QB (a+b+1)) core.result.Result.Ok
    (fun p => rational.core.merge_loop.body L R s o run p.1 p.2.1 p.2.2) ?_ ?_
    (alloc.vec.Vec.with_capacity _ sz) 0#usize 0#usize (by simp) (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) (by simp [FitsTerms,alloc.vec.Vec.with_capacity])
  · intro v i j hi hj len fit more
    have room : v.val.length < Usize.max := by omega
    obtain ⟨c,hc,il,jr⟩ := pickOk arity L R i j o hi hj more ml mr
    have go : i < L.len ∨ j < R.len := by scalar_tac
    unfold pick at hc
    simp only [rational.core.merge_loop.body,← ite_or,go,ite_true,hc,bind_ok]
    cases c with
    | lt =>
      have lj := jr (by decide)
      obtain ⟨l,hl,el⟩ := advanceIndex j R.len (by scalar_tac)
      obtain ⟨y,hy,fy⟩ := qRight (a := a) s _ (fr _ (List.getElem_mem lj))
      obtain ⟨w,hw,sw,fw⟩ := pushFits room fit (R.val[j.val].1,y) fy
      refine ⟨w,i,l,?_,hi,by omega,by omega,sw,fw⟩
      simp only [sliceGet R j lj,bind_ok,uncurry,hy,monomialClone,hw,hl]
    | gt =>
      have li := il (by decide)
      obtain ⟨k,hk,ek⟩ := advanceIndex i L.len (by scalar_tac)
      obtain ⟨w,hw,sw,fw⟩ := pushFits room fit L.val[i.val] (qGrow (fl _ (List.getElem_mem li)) (by omega))
      refine ⟨w,k,j,?_,by omega,hj,by omega,sw,fw⟩
      simp only [sliceGet L i li,bind_ok,qTermClone,hw,hk]
    | eq =>
      have li := il (by decide)
      have lj := jr (by decide)
      obtain ⟨k,hk,ek⟩ := advanceIndex i L.len (by scalar_tac)
      obtain ⟨l,hl,el⟩ := advanceIndex j R.len (by scalar_tac)
      have fx := fl _ (List.getElem_mem li)
      have fy := fr _ (List.getElem_mem lj)
      let x := L.val[i.val].2
      let y := R.val[j.val].2
      have comb : ∃ z, rational.core.combine x y s run = ok (.Ok z) ∧ QB (a+b+1) z := by
        cases s
        · obtain ⟨_,h,z,rfl,f,_⟩ := returns (qPlus fx fy run hr cap); exact ⟨z,h,f⟩
        · obtain ⟨_,h,z,rfl,f,_⟩ := returns (qMinus fx fy run hr cap); exact ⟨z,h,f⟩
      obtain ⟨z,hz,fz⟩ := comb; dsimp only [x,y] at hz
      simp only [sliceGet L i li,sliceGet R j lj,bind_ok,uncurry,hz,core.result.Result.Insts.CoreOpsTry.branch,
        rational.core.push_nonzero,qzero _ fz.1,monomialClone,hk,hl]
      split
      · exact ⟨v,k,l,by simp,by omega,by omega,by omega,by omega,fit⟩
      · obtain ⟨w,hw,sw,fw⟩ := pushFits room fit (L.val[i.val].1,z) fz
        exact ⟨w,k,l,by simp [hw],by omega,by omega,by omega,sw,fw⟩
  · intro v i j hi hj
    simp only [rational.core.merge_loop.body,show ¬ i < L.len by scalar_tac,show ¬ j < R.len by scalar_tac,ite_false]

theorem zRing {n : Nat} {o : Order} {x y : ZS}
    (hx : zRep n o (zValue n x) x) (hy : zRep n o (zValue n y) y) :
    integer.core.MultivariateIntegerPolynomial.check_ring x y = ok (.Ok ()) := by
  have eq : x.variable_count = y.variable_count := by have := hx.1; have := hy.1; scalar_tac
  cases o <;> simp [integer.core.MultivariateIntegerPolynomial.check_ring,eq,hx.2.1,hy.2.1,
    monomial.MonomialOrder.Insts.CoreCmpPartialEqMonomialOrder.eq]

theorem zAddSuccess {n a b : Nat} {o : Order} {x y : ZS} (arity : n ≤ 2^32)
    (hx : zRep n o (zValue n x) x) (hy : zRep n o (zValue n y) y)
    (fx : FitsTerms (ZB a) x.terms.val) (fy : FitsTerms (ZB b) y.terms.val)
    (cap : workspace (a+b+1)) (size : x.terms.val.length+y.terms.val.length ≤ Usize.max) :
    integer.core.MultivariateIntegerPolynomial.add x y ⦃ success fun p =>
      zRep n o (zValue n x + zValue n y) p ∧ p.terms.val.length ≤ x.terms.val.length+y.terms.val.length ∧
      FitsTerms (ZB (a+b+1)) p.terms.val ⦄ := by
  obtain ⟨w,hw,len,fit⟩ := zMerge arity false o x.terms.deref y.terms.deref
    (fun t h => (hx.2.2.1.1 t (by simpa [alloc.vec.Vec.deref] using h)).1)
    (fun t h => (hy.2.2.1.1 t (by simpa [alloc.vec.Vec.deref] using h)).1)
    (a := a) (b := b) (by simpa [alloc.vec.Vec.deref] using fx) (by simpa [alloc.vec.Vec.deref] using fy)
    cap (by simpa [alloc.vec.Vec.deref] using size)
  have h : integer.core.MultivariateIntegerPolynomial.add x y = ok (.Ok {x with terms := w}) := by
    simp only [integer.core.MultivariateIntegerPolynomial.add,zRing hx hy,bind_ok,hx.2.1,hw,
      core.result.Result.Insts.CoreOpsTry.branch,integer.core.MultivariateIntegerPolynomial.with_terms]
  rw [h,spec_ok]
  exact ⟨_,rfl,zAdd n o x y hx hy _ h,by simpa [alloc.vec.Vec.deref] using len,fit⟩

theorem zSubtractSuccess {n a b : Nat} {o : Order} {x y : ZS} (arity : n ≤ 2^32)
    (hx : zRep n o (zValue n x) x) (hy : zRep n o (zValue n y) y)
    (fx : FitsTerms (ZB a) x.terms.val) (fy : FitsTerms (ZB b) y.terms.val)
    (cap : workspace (a+b+1)) (size : x.terms.val.length+y.terms.val.length ≤ Usize.max) :
    integer.core.MultivariateIntegerPolynomial.subtract x y ⦃ success fun p =>
      zRep n o (zValue n x - zValue n y) p ∧ p.terms.val.length ≤ x.terms.val.length+y.terms.val.length ∧
      FitsTerms (ZB (a+b+1)) p.terms.val ⦄ := by
  obtain ⟨w,hw,len,fit⟩ := zMerge arity true o x.terms.deref y.terms.deref
    (fun t h => (hx.2.2.1.1 t (by simpa [alloc.vec.Vec.deref] using h)).1)
    (fun t h => (hy.2.2.1.1 t (by simpa [alloc.vec.Vec.deref] using h)).1)
    (a := a) (b := b) (by simpa [alloc.vec.Vec.deref] using fx) (by simpa [alloc.vec.Vec.deref] using fy)
    cap (by simpa [alloc.vec.Vec.deref] using size)
  have h : integer.core.MultivariateIntegerPolynomial.subtract x y = ok (.Ok {x with terms := w}) := by
    simp only [integer.core.MultivariateIntegerPolynomial.subtract,zRing hx hy,bind_ok,hx.2.1,hw,
      core.result.Result.Insts.CoreOpsTry.branch,integer.core.MultivariateIntegerPolynomial.with_terms]
  rw [h,spec_ok]
  exact ⟨_,rfl,zSubtract n o x y hx hy _ h,by simpa [alloc.vec.Vec.deref] using len,fit⟩

theorem qRing {n : Nat} {o : Order} {x y : QS}
    (hx : qRep n o (qValue n x) x) (hy : qRep n o (qValue n y) y) :
    rational.core.MultivariateRationalPolynomial.check_ring x y = ok (.Ok ()) := by
  have eq : x.variable_count = y.variable_count := by have := hx.1; have := hy.1; scalar_tac
  cases o <;> simp [rational.core.MultivariateRationalPolynomial.check_ring,eq,hx.2.1,hy.2.1,
    monomial.MonomialOrder.Insts.CoreCmpPartialEqMonomialOrder.eq]

theorem qAddSuccess {n a b : Nat} {o : Order} {x y : QS} (arity : n ≤ 2^32)
    (hx : qRep n o (qValue n x) x) (hy : qRep n o (qValue n y) y)
    (fx : FitsTerms (QB a) x.terms.val) (fy : FitsTerms (QB b) y.terms.val)
    (cap : workspace (a+b+1)) (size : x.terms.val.length+y.terms.val.length ≤ Usize.max) (run : Exec) (hr : ready (some run)) :
    rational.core.MultivariateRationalPolynomial.add x y run ⦃ success fun p =>
      qRep n o (qValue n x + qValue n y) p ∧ p.terms.val.length ≤ x.terms.val.length+y.terms.val.length ∧
      FitsTerms (QB (a+b+1)) p.terms.val ⦄ := by
  obtain ⟨w,hw,len,fit⟩ := qMerge arity false o x.terms.deref y.terms.deref
    (fun t h => (hx.2.2.1.1 t (by simpa [alloc.vec.Vec.deref] using h)).1)
    (fun t h => (hy.2.2.1.1 t (by simpa [alloc.vec.Vec.deref] using h)).1)
    (a := a) (b := b) (by simpa [alloc.vec.Vec.deref] using fx) (by simpa [alloc.vec.Vec.deref] using fy)
    cap (by simpa [alloc.vec.Vec.deref] using size) run hr
  have h : rational.core.MultivariateRationalPolynomial.add x y run = ok (.Ok {x with terms := w}) := by
    simp only [rational.core.MultivariateRationalPolynomial.add,qRing hx hy,bind_ok,hx.2.1,hw,
      core.result.Result.Insts.CoreOpsTry.branch,rational.core.MultivariateRationalPolynomial.with_terms]
  rw [h,spec_ok]
  exact ⟨_,rfl,qAdd n o x y run hx hy _ h,by simpa [alloc.vec.Vec.deref] using len,fit⟩

theorem qSubtractSuccess {n a b : Nat} {o : Order} {x y : QS} (arity : n ≤ 2^32)
    (hx : qRep n o (qValue n x) x) (hy : qRep n o (qValue n y) y)
    (fx : FitsTerms (QB a) x.terms.val) (fy : FitsTerms (QB b) y.terms.val)
    (cap : workspace (a+b+1)) (size : x.terms.val.length+y.terms.val.length ≤ Usize.max) (run : Exec) (hr : ready (some run)) :
    rational.core.MultivariateRationalPolynomial.subtract x y run ⦃ success fun p =>
      qRep n o (qValue n x - qValue n y) p ∧ p.terms.val.length ≤ x.terms.val.length+y.terms.val.length ∧
      FitsTerms (QB (a+b+1)) p.terms.val ⦄ := by
  obtain ⟨w,hw,len,fit⟩ := qMerge arity true o x.terms.deref y.terms.deref
    (fun t h => (hx.2.2.1.1 t (by simpa [alloc.vec.Vec.deref] using h)).1)
    (fun t h => (hy.2.2.1.1 t (by simpa [alloc.vec.Vec.deref] using h)).1)
    (a := a) (b := b) (by simpa [alloc.vec.Vec.deref] using fx) (by simpa [alloc.vec.Vec.deref] using fy)
    cap (by simpa [alloc.vec.Vec.deref] using size) run hr
  have h : rational.core.MultivariateRationalPolynomial.subtract x y run = ok (.Ok {x with terms := w}) := by
    simp only [rational.core.MultivariateRationalPolynomial.subtract,qRing hx hy,bind_ok,hx.2.1,hw,
      core.result.Result.Insts.CoreOpsTry.branch,rational.core.MultivariateRationalPolynomial.with_terms]
  rw [h,spec_ok]
  exact ⟨_,rfl,qSubtract n o x y run hx hy _ h,by simpa [alloc.vec.Vec.deref] using len,fit⟩

end Cedar.Verified.Poly.Multivariate
