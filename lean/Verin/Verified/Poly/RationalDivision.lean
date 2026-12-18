module
public import Verin.Verified.Poly.DivisionErrors
public import Verin.Verified.Poly.ExactRemainder
public section
namespace Verin.Verified.Poly.Multivariate
open Aeneas Std Result ControlFlow Returned verin_polynomials verin_polynomials.multivariate
open rational.core.MultivariateRationalPolynomial

private theorem cloneSelf (a : QS) : rational.MultivariateRationalPolynomial.Insts.CoreCloneClone.clone a = ok a := by
  have cp := copyVec (core.clone.CloneTuple2 monomial.Monomial.Insts.CoreCloneClone
    verin_arithmetic.rational.Rational.Insts.CoreCloneClone) qTermClone a.terms
  have e : alloc.vec.CloneVec.clone (core.clone.CloneTuple2 monomial.Monomial.Insts.CoreCloneClone
      verin_arithmetic.rational.Rational.Insts.CoreCloneClone) a.terms = ok a.terms := by
    cases h : alloc.vec.CloneVec.clone _ a.terms <;> simp [h,WP.spec_ok,WP.spec_vis,WP.spec_div] at cp ⊢
    exact cp
  simp [rational.MultivariateRationalPolynomial.Insts.CoreCloneClone.clone,
    monomial.MonomialOrder.Insts.CoreCloneClone.clone,e,lift,core.clone.impls.CloneUsize.clone]

private abbrev StateQ := Vec (Vec (M × Q)) × Vec (M × Q) × QS
private abbrev OutputQ := Vec QS × QS
private def Answer (n : Nat) (o : Order) (ds : List QS) (p : StateQ) (z : OutputQ) : Prop :=
  (∀ a ∈ z.1.val, a.variable_count.val = n ∧ a.order = o) ∧
  z.2.variable_count.val = n ∧ z.2.order = o ∧
  Suffix ratValue Normal (fun _ _ => True) o (ds.map (qValue n)) (qValue n p.2.2) (rows p.1) p.2.1.val
    (z.1.val.map (fun a => a.terms.val)) z.2.terms.val

private theorem nonempty {n : Nat} {d : QS} (ne : qValue n d ≠ 0) : d.terms.val ≠ [] := by
  intro e; apply ne; simp [qValue,e,sparse]

private abbrev Exit := core.result.Result OutputQ error.PolynomialError
private def Outcome (n : Nat) (o : Order) (ds : List QS) (p : StateQ) : Exit → Prop
  | .Ok z => Answer n o ds p z
  | .Err e => ResourceError e

set_option maxHeartbeats 1800000 in
private theorem oneStep (n : Nat) (o : Order) (a : QS) (ds : Buf QS) (run : Exec)
    (ha : qRep n o (qValue n a) a) (hd : ∀ d ∈ ds.val, qRep n o (qValue n d) d ∧ qValue n d ≠ 0)
    (qs : Vec (Vec (M × Q))) (r : Vec (M × Q)) (f : QS) (len : qs.val.length = ds.val.length)
    (rep : qRep n o (qValue n f) f) (z : Exit) {out}
    (h : divide_by_list_loop1.body a ds run qs r f = ok out)
    (next : match out with
      | .done res => res = z
      | .cont (u,v,g) => u.val.length = ds.val.length → qRep n o (qValue n g) g → Outcome n o ds.val (u,v,g) z) :
    Outcome n o ds.val (qs,r,f) z := by
  simp only [divide_by_list_loop1.body,core.slice.Slice.first,alloc.vec.Vec.deref,bind_ok] at h
  cases he : f.terms.val with
  | nil =>
    simp [he,core.option.OptionShared0T.cloned,with_terms] at h
    obtain ⟨u,hu,h⟩ := splitBind h
    simp at h; subst out
    cases next
    have eu := finishRows (with_terms a) (fun v => {a with terms := v}) (fun _ => rfl) ds.len qs hu
    simp only [Outcome,Answer]
    simp only [eu,List.map_map,Function.comp_def]
    refine ⟨?_,ha.1,ha.2.1,?_⟩
    · simp [ha.1,ha.2.1]
    · rw [show qValue n f = 0 by simp [qValue,he,sparse]]
      exact Suffix.done (by simp [rows,len])
  | cons t ts =>
    obtain ⟨m,c⟩ := t
    have can := rep.2.2.1
    rw [he] at can
    obtain ⟨hm,hc,_⟩ := can.1 (m,c) (by simp)
    have lead : leading o (qValue n f) (power n m) ∧ (qValue n f).coeff (power n m) = ratValue c := by
      unfold qValue; rw [he]; exact canonicalLeading can
    simp [he,core.option.OptionShared0T.cloned,qTermClone] at h
    obtain ⟨check,_,h⟩ := splitBind h
    cases check with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        error.PolynomialError.Insts.CoreConvertFromInterrupt.from] at h
      subst out; cases next; trivial
    | Ok =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      obtain ⟨choice,hs,h⟩ := splitBind h
      cases choice with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        subst out; cases next; exact qSearchError m c ds run hd hs
      | Ok opt =>
        have found := qFirstDivision n o m c hm hc ds
          (fun d mem => ⟨nonempty (hd d mem).2,(hd d mem).1.2.2.1⟩) run hs
        have test (d : QS) (mem : d ∈ ds.val) := qReducibleIff n o m c d (qValue n f)
          (nonempty (hd d mem).2) (hd d mem).1.2.2.1
        simp only [bind_ok] at h
        cases opt with
        | none =>
          obtain ⟨w,hw,h⟩ := splitBind h
          simp [alloc.vec.Vec.remove,he] at h
          subst out
          have tail := next len ⟨rep.1,rep.2.1,by
            simp only [alloc.vec.Vec.val,alloc.vec.Vec.from,Slice.from_val]
            exact ⟨fun u hu => can.1 u (by simp [hu]),
            (List.pairwise_cons.mp can.2).2⟩,rfl⟩
          cases z
          case Err => exact tail
          obtain ⟨a1,a2,a3,tr⟩ := tail
          refine ⟨a1,a2,a3,Suffix.move (m,c) hm hc lead.1 lead.2 ?_ ?_⟩
          · intro d mem
            obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
            obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hb
            exact mt (test _ hb).mpr (found j hj)
          · rw [lead.2,← pushed hw]
            have sub : qValue n f - MvPolynomial.monomial (power n m) (ratValue c) = sparse ratValue n ts := by
              simp [qValue,he,sparse]
            rw [sub]; simpa only [qValue,alloc.vec.Vec.val,alloc.vec.Vec.from,Slice.from_val] using tr
        | some triple =>
          obtain ⟨i,d,x⟩ := triple
          obtain ⟨hi,skip,t,head,dm,de,vx,ex⟩ := found
          obtain ⟨b,hb,h⟩ := splitBind h
          rw [sliceGet ds i hi] at hb
          cases Result.ok_injective hb
          obtain ⟨pr,hp,h⟩ := splitBind h
          cases pr with
          | Err =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
            subst out; cases next; exact qScaleError (hd _ (List.getElem_mem hi)).1 dm hp
          | Ok p =>
            have db := (hd _ (List.getElem_mem hi)).1
            obtain ⟨np,op,cp,ep⟩ := qScale n o _ d x run db dm vx p hp
            simp only [bind_ok] at h
            obtain ⟨diff,hdiff,h⟩ := splitBind h
            cases diff with
            | Err =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
              subst out; cases next; exact qSubtractError rep ⟨np,op,cp,rfl⟩ hdiff
            | Ok g =>
              obtain ⟨ng,og,cg,eg⟩ := qSubtract n o f p run rep ⟨np,op,cp,rfl⟩ g hdiff
              simp only [bind_ok] at h
              obtain ⟨⟨v,back⟩,hv,h⟩ := splitBind h
              obtain ⟨w,hw,h⟩ := splitBind h
              simp at h; subst out
              have row := rowPush qs i (by omega) (by rw [alloc.vec.Vec.index_mut_slice_index]; exact hv) hw
              have length := congrArg List.length row
              simp [rows,len] at length
              have suffix := next length ⟨ng,og,cg,rfl⟩
              cases z
              case Err => exact suffix
              obtain ⟨a1,a2,a3,tr⟩ := suffix
              obtain ⟨tail,ht⟩ := List.head?_eq_some_iff.mp head
              have ld : leading o (qValue n ds.val[i.val]) (power n t.1) ∧
                  (qValue n ds.val[i.val]).coeff (power n t.1) = ratValue t.2 := by
                unfold qValue; rw [ht]; exact canonicalLeading (ht ▸ db.2.2.1)
              have mul : ratValue x * (qValue n ds.val[i.val]).coeff (power n t.1) = (qValue n f).coeff (power n m) := by
                rw [lead.2,ld.2,ex]
              refine ⟨a1,a2,a3,Suffix.reduce ⟨i.val,by simpa⟩ (d,x) dm vx lead.1
                (k := power n t.1) ?_ ?_ de ?_ ?_ ?_⟩
              · simpa using ld.1
              · intro j hj
                have jl : j.val < ds.val.length := by simpa using j.isLt
                rw [List.getElem_map]
                exact mt (test _ (List.getElem_mem jl)).mpr (skip _ hj)
              · trivial
              · rw [List.getElem_map]; exact mul
              · rw [List.getElem_map,← row]
                rw [ep,mul_comm] at eg
                rw [← eg]; exact tr

private theorem runLoop (n : Nat) (o : Order) (a : QS) (ds : Buf QS) (run : Exec)
    (ha : qRep n o (qValue n a) a) (hd : ∀ d ∈ ds.val, qRep n o (qValue n d) d ∧ qValue n d ≠ 0)
    (qs : Vec (Vec (M × Q))) (len : qs.val.length = ds.val.length) (z : Exit)
    (h : divide_by_list_loop1 a ds run qs (alloc.vec.Vec.new _) a = ok z) :
    Outcome n o ds.val (qs,alloc.vec.Vec.new _,a) z := by
  refine loopOk (fun p : StateQ => divide_by_list_loop1.body a ds run p.1 p.2.1 p.2.2)
    (fun p res => res = z → p.1.val.length = ds.val.length →
      qRep n o (qValue n p.2.2) p.2.2 → Outcome n o ds.val p z) ?_ ?_ _ _ h rfl len ha
  · rintro ⟨u,v,f⟩ _ e rfl l rep
    exact oneStep n o a ds run ha hd u v f l rep _ e rfl
  · rintro ⟨u,v,f⟩ ⟨w,t,g⟩ _ e ih rfl l rep
    exact oneStep n o a ds run ha hd u v f l rep _ e (ih rfl)

/-- Successful list division follows the first-applicable-divisor trace and
    returns canonical quotients and a fully reduced remainder. -/
theorem qDivision (n : Nat) (o : Order) (a : QS) (ds : Buf QS) (run : Exec) : qDivisionSpec n o a ds run := by
  intro ha hd z h
  unfold divide_by_list at h
  obtain ⟨check,_,h⟩ := splitBind h
  cases check with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,cloneSelf] at h
    obtain ⟨qs,hq,h⟩ := splitBind h
    have e := initRows (T := M × Q) ds.len (v := qs) hq
    have len := congrArg List.length e
    simp [rows] at len
    obtain ⟨shape,nr,ord,tr⟩ := runLoop n o a ds run ha hd qs len (.Ok z) h
    simp only [e,alloc.vec.Vec.new] at tr
    have start := Suffix.start (ds := ds.val.map (qValue n)) (by simpa using tr :
      Suffix ratValue Normal (fun _ _ => True) o (ds.val.map (qValue n)) (qValue n a)
        (List.replicate (ds.val.map (qValue n)).length []) [] (z.1.val.map (fun p => p.terms.val)) z.2.terms.val)
    obtain ⟨cq,cr,trace⟩ := start
    apply divisionFromTrace
    · intro q mem
      exact ⟨(shape q mem).1,(shape q mem).2,cq _ (List.mem_map_of_mem mem),rfl⟩
    · exact ⟨nr,ord,cr,rfl⟩
    · rw [List.map_map] at trace; exact trace

private theorem divisionError {n : Nat} {o : Order} {a : QS} {ds : Buf QS} {run : Exec} {e}
    (ha : qRep n o (qValue n a) a) (hd : ∀ d ∈ ds.val, qRep n o (qValue n d) d ∧ qValue n d ≠ 0)
    (h : divide_by_list a ds run = ok (.Err e)) : ResourceError e := by
  unfold divide_by_list at h
  obtain ⟨check,hc,h⟩ := splitBind h
  cases check with
  | Err =>
    unfold check_divisors check_divisors_loop at hc
    suffices ∀ (i : Usize) (e : error.PolynomialError), loop (check_divisors_loop.body a ds) i = ok (.Err e) → False by
      exact (this _ _ hc).elim
    intro i e ret
    refine loopOk (check_divisors_loop.body a ds) (fun _ r => r = .Err e → False) ?_ ?_ i _ ret rfl
    · rintro j _ body rfl
      simp only [check_divisors_loop.body] at body
      split at body
      · have jl : j.val < ds.val.length := by scalar_tac
        obtain ⟨rep,nz⟩ := hd _ (List.getElem_mem jl)
        simp [sliceGet _ _ jl,qRing ha rep,core.result.Result.Insts.CoreOpsTry.branch,
          rational.MultivariateRationalPolynomial.is_zero,alloc.vec.Vec.is_empty,nonempty nz] at body
        obtain ⟨_,_,body⟩ := splitBind body; simp at body
      · simp at body
    · exact fun _ _ _ _ ih => ih
  | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,cloneSelf] at h
    obtain ⟨qs,hq,h⟩ := splitBind h
    have len := congrArg List.length (initRows (T := M × Q) ds.len (v := qs) hq)
    simp [rows] at len
    exact runLoop n o a ds run ha hd qs len (.Err e) h

/-- A nonzero remainder certifies nondivisibility; only exponent overflow
    or interruption may prevent a mathematical verdict. -/
theorem qExactDivision (n : Nat) (o : Order) (a b : QS) (run : Exec) : qExactDivisionSpec n o a b run := by
  intro ha hb nz out h
  unfold divide_exact at h
  obtain ⟨ds,hds,h⟩ := splitBind h
  have one : ds.val = [b] := by
    simp [core.slice.raw.from_ref] at hds; subst ds; simp
  have hd : ∀ d ∈ ds.val, qRep n o (qValue n d) d ∧ qValue n d ≠ 0 := by simp [one,hb,nz]
  obtain ⟨res,hr,h⟩ := splitBind h
  cases res with
  | Err e =>
    have allowed := divisionError ha hd hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    subst out; cases e <;> simp [ResourceError] at allowed ⊢
  | Ok pair =>
    obtain ⟨qs,r⟩ := pair
    obtain ⟨len,cq,cr,eq,irr,_⟩ := qDivision n o a ds run ha hd _ hr
    simp only [one,List.length_cons,List.length_nil] at len
    obtain ⟨q,qsOne⟩ := List.length_eq_one_iff.mp len
    have rep := cq q (by simp [qsOne])
    simp [qsOne,one] at eq irr
    simp [core.result.Result.Insts.CoreOpsTry.branch,rational.MultivariateRationalPolynomial.is_zero,
      alloc.vec.Vec.is_empty] at h
    split at h
    · rename_i empty
      simp [alloc.vec.Vec.remove,qsOne] at h
      subst out
      exact ⟨rep,by simpa [qValue,empty,sparse] using eq⟩
    · rename_i ne
      simp at h; subst out
      have rn : qValue n r ≠ 0 := by
        obtain ⟨t,ts,ht⟩ := List.exists_cons_of_ne_nil ne
        have can := cr.2.2.1
        rw [ht] at can
        have mem := (canonicalLeading can).1.1
        unfold qValue; rw [ht]; intro zero; simp [zero] at mem
      exact notExact (eligible := (fun _ _ => True)) (fun _ _ => trivial) eq rn irr

end Verin.Verified.Poly.Multivariate
