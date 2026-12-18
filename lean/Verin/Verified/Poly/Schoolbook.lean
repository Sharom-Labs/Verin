module

public import Verin.Verified.Poly.Multivariate

/-! Composition of the sparse schoolbook contracts. The integer and rational
    extractions have definitionally equal loop bodies after abstracting the
    row operation. On a successful path neither interruption nor an error in
    a primitive can be silently turned into a zero row. -/
public section
namespace Verin.Verified.Poly.Multivariate
open Aeneas Std Result ControlFlow verin_polynomials.multivariate

private theorem bindReturned {α β : Type} {x : Result α} {k : α → Result β} {y : β}
    (h : Aeneas.Std.bind x k = ok y) : ∃ a, x = ok a ∧ k a = ok y := by
  cases x <;> simp_all

private theorem readTerm {α : Type} (v : Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  have s : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i
      ⦃ x => x = v.val[i.val] ⦄ := by
    step
    assumption
  cases eq : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i <;>
    simp [eq, WP.spec_ok, WP.spec_vis, WP.spec_div] at s ⊢
  exact s

private theorem nextIndex (i l : Usize) (h : i < l) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  have s : (i + 1#usize : Result Usize) ⦃ j => j.val = i.val + 1 ⦄ := by
    step
    assumption
  cases eq : (i + 1#usize : Result Usize) <;> simp [eq, WP.spec_ok, WP.spec_vis, WP.spec_div] at s ⊢
  exact s

private abbrev ErrorP := verin_polynomials.error.PolynomialError
private abbrev Return (P : Type) := Result (core.result.Result P ErrorP)

-- This is the common body of the two extracted loops. The applications
-- below check that identification by definitional equality, not an axiom.
private def body {C P : Type} (ts : Vec (M × C)) (row : P → M × C → Return P)
    (s : P × Usize) : Result (ControlFlow (P × Usize) (core.result.Result P ErrorP)) := do
  let p := s.1
  let i := s.2
  if i < ts.len then
    let term ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) ts i
    let r ← row p term
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue q =>
      let j ← i + 1#usize
      ok (cont (q, j))
    | core.ops.control_flow.ControlFlow.Break err =>
      let r' ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual P
        (core.convert.FromSame ErrorP) err
      ok (done r')
  else ok (done (.Ok p))

private theorem schoolbook {C P R : Type} [CommRing R] {n : Nat}
    (read : C → R) (rep : Polynomial n R → P → Prop) (ts : Vec (M × C))
    (b : Polynomial n R) (row : P → M × C → Return P)
    (stepRow : ∀ p v t, rep v p → t ∈ ts.val →
      OnSuccess (row p t) (rep (v + b * MvPolynomial.monomial (power n t.1) (read t.2))))
    (p : P) (i : Usize) (v : Polynomial n R) (hp : rep v p) :
    OnSuccess (loop (body ts row) (p, i)) (rep (v + sparse read n (ts.val.drop i.val) * b)) := by
  intro out h
  rw [loop] at h
  simp only [body] at h
  by_cases hi : i < ts.len
  · have hi' : i.val < ts.val.length := by scalar_tac
    obtain ⟨j, hj, hj'⟩ := nextIndex i ts.len hi
    have ht := readTerm ts i hi'
    rw [ite_eq_left hi] at h
    simp only [ht, bind_ok, Std.bind_assoc] at h
    obtain ⟨result, hr, h'⟩ := bindReturned h
    cases result with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h'
    | Ok q =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, hj] at h'
      have hq := stepRow p v _ hp (List.getElem_mem hi') q hr
      have ih := schoolbook read rep ts b row stepRow q j _ hq out h'
      rw [hj'] at ih
      rw [List.drop_eq_getElem_cons hi', sparse, add_mul, ← add_assoc]
      convert ih using 3
      exact mul_comm _ _
  · have hi' : ts.val.length ≤ i.val := by scalar_tac
    rw [ite_eq_right hi] at h
    simp only [bind_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at h
    subst h
    simpa [List.drop_eq_nil_of_le hi', sparse] using hp
termination_by ts.val.length - i.val
decreasing_by omega

-- Instantiate the shared invariant with the two distinct row operations.

private theorem zLoop (a b : ZS) (run : Exec) (p : ZS) (i : Usize) :
    integer.core.MultivariateIntegerPolynomial.multiply_schoolbook_loop a b run p i =
      loop (body a.terms fun p t => integer.core.schoolbook_row p t b run) (p, i) := by
  unfold integer.core.MultivariateIntegerPolynomial.multiply_schoolbook_loop
  congr 1
  funext s
  rcases s with ⟨r, j⟩
  simp only [integer.core.MultivariateIntegerPolynomial.multiply_schoolbook_loop.body, body]
  by_cases hj : j < a.terms.len
  · simp only [hj, ↓reduceIte]
    congr 1; funext term; congr 1; funext row; congr 1; funext cf
    cases cf <;> rfl
  · simp only [hj, ↓reduceIte]

private theorem qLoop (a b : QS) (run : Exec) (p : QS) (i : Usize) :
    rational.core.MultivariateRationalPolynomial.multiply_schoolbook_loop a b run p i =
      loop (body a.terms fun p t => rational.core.schoolbook_row p t b run) (p, i) := by
  unfold rational.core.MultivariateRationalPolynomial.multiply_schoolbook_loop
  congr 1
  funext s
  rcases s with ⟨r, j⟩
  simp only [rational.core.MultivariateRationalPolynomial.multiply_schoolbook_loop.body, body]
  by_cases hj : j < a.terms.len
  · simp only [hj, ↓reduceIte]
    congr 1; funext term; congr 1; funext row; congr 1; funext cf
    cases cf <;> rfl
  · simp only [hj, ↓reduceIte]

/-- The integer product needs only the contracts for adding a row and
    multiplying by a single term. No assumption that `Run.check` succeeds. -/
theorem zMultiplyOfAddScale {n : Nat} {o : Order} (a b : ZS) (run : Exec)
    (add : ∀ x y, zAddSpec n o x y) (scale : ∀ m c, zScaleSpec n o b m c run) :
    zMultiplySpec n o a b run := by
  intro ha hb out h
  unfold integer.core.MultivariateIntegerPolynomial.multiply_schoolbook at h
  obtain ⟨ringCheck, _, h⟩ := bindReturned h
  cases ringCheck with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨check, hcheck, h⟩ := bindReturned h
    cases check with
    | Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        verin_polynomials.error.PolynomialError.Insts.CoreConvertFromInterrupt.from] at h
    | Ok =>
      simp only [integer.core.MultivariateIntegerPolynomial.with_terms, bind_ok] at h
      let start : ZS := ⟨a.variable_count, a.order, alloc.vec.Vec.new _⟩
      have hs : zRep n o 0 start := ⟨ha.1, ha.2.1, by simp [start, canonical], by simp [start, zValue, sparse]⟩
      suffices zRep n o (0 + sparse value n (a.terms.val.drop (0#usize).val) * zValue n b) out by
        simpa [zValue] using this
      refine schoolbook value (zRep n o) a.terms (zValue n b)
        (fun p t => integer.core.schoolbook_row p t b run) ?_ start 0#usize 0 hs out (by rw [← zLoop]; exact h)
      rintro p v ⟨m,c⟩ hp ht q hq
      have okTerm := ha.2.2.1.1 _ ht
      simp only [integer.core.schoolbook_row, hcheck, core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok] at hq
      obtain ⟨prod, hprod, hq⟩ := bindReturned hq
      cases prod with
      | Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hq
      | Ok row =>
        simp only [bind_ok] at hq
        have hr := scale m c hb okTerm.1 okTerm.2.1 row hprod
        have result := add p row (by rw [hp.2.2.2]; exact hp) (by rw [hr.2.2.2]; exact hr) q hq
        rw [hp.2.2.2, hr.2.2.2] at result
        exact result

/-- The rational product needs only the contracts for adding a row and
    multiplying by a single term. No assumption that `Run.check` succeeds. -/
theorem qMultiplyOfAddScale {n : Nat} {o : Order} (a b : QS) (run : Exec)
    (add : ∀ x y, qAddSpec n o x y run) (scale : ∀ m c, qScaleSpec n o b m c run) :
    qMultiplySpec n o a b run := by
  intro ha hb out h
  unfold rational.core.MultivariateRationalPolynomial.multiply_schoolbook at h
  obtain ⟨ringCheck, _, h⟩ := bindReturned h
  cases ringCheck with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨check, hcheck, h⟩ := bindReturned h
    cases check with
    | Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        verin_polynomials.error.PolynomialError.Insts.CoreConvertFromInterrupt.from] at h
    | Ok =>
      simp only [rational.core.MultivariateRationalPolynomial.with_terms, bind_ok] at h
      let start : QS := ⟨a.variable_count, a.order, alloc.vec.Vec.new _⟩
      have hs : qRep n o 0 start := ⟨ha.1, ha.2.1, by simp [start, canonical], by simp [start, qValue, sparse]⟩
      suffices qRep n o (0 + sparse ratValue n (a.terms.val.drop (0#usize).val) * qValue n b) out by
        simpa [qValue] using this
      refine schoolbook ratValue (qRep n o) a.terms (qValue n b)
        (fun p t => rational.core.schoolbook_row p t b run) ?_ start 0#usize 0 hs out (by rw [← qLoop]; exact h)
      rintro p v ⟨m,c⟩ hp ht q hq
      have okTerm := ha.2.2.1.1 _ ht
      simp only [rational.core.schoolbook_row, hcheck, core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok] at hq
      obtain ⟨prod, hprod, hq⟩ := bindReturned hq
      cases prod with
      | Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hq
      | Ok row =>
        simp only [bind_ok] at hq
        have hr := scale m c hb okTerm.1 okTerm.2.1 row hprod
        have result := add p row (by rw [hp.2.2.2]; exact hp) (by rw [hr.2.2.2]; exact hr) q hq
        rw [hp.2.2.2, hr.2.2.2] at result
        exact result

end Verin.Verified.Poly.Multivariate
