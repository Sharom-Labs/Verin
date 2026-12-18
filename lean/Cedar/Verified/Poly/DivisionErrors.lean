module
public import Cedar.Verified.Poly.MergeSuccess

/-! Only resource errors can leave a well-formed divisor search or row
    subtraction. The exponent limit applies to intermediate rows too. -/
@[expose] public section
namespace Cedar.Verified.Poly.Multivariate
open Aeneas Std Result ControlFlow Returned cedar_polynomials cedar_polynomials.multivariate

def ResourceError : error.PolynomialError → Prop
  | .Interrupted _ | .ExponentOverflow => True
  | _ => False

private theorem exitBody {A B : Type} {body : A → Result (ControlFlow A B)} {x : A} {y : B}
    (h : loop body x = ok y) : ∃ u, body u = ok (.done y) :=
  loopOk body (fun _ y => ∃ u, body u = ok (.done y)) (fun a _ e => ⟨a,e⟩) (fun _ _ _ _ ih => ih) x y h

private theorem powerError {n : Nat} {a b : M} (ha : validMonomial n a) (hb : validMonomial n b)
    {e} (h : monomial.Monomial.multiply a b = ok (.Err e)) : ResourceError e := by
  unfold monomial.Monomial.multiply at h
  obtain ⟨l,hl,h⟩ := splitBind h
  obtain ⟨r,hr,h⟩ := splitBind h
  have ll : l.val.length = n := by rw [implExponents hl]; exact ha.1
  have lr : r.val.length = n := by rw [implExponents hr]; exact hb.1
  have same : l.len = r.len := by scalar_tac
  simp only [same,bne_self_eq_false,Bool.false_eq_true,ite_false] at h
  obtain ⟨_,_,h⟩ := splitBind h
  obtain ⟨⟨_,_⟩,_,h⟩ := splitBind h
  simp only [uncurry,monomial.Monomial.multiply_loop] at h
  obtain ⟨⟨s,i⟩,h⟩ := exitBody h
  simp only [monomial.Monomial.multiply_loop.body] at h
  split at h
  · obtain ⟨_,_,h⟩ := splitBind h
    obtain ⟨_,_,h⟩ := splitBind h
    obtain ⟨z,_,h⟩ := splitBind h
    cases z with
    | none => simp at h; subst e; trivial
    | some =>
      obtain ⟨_,_,h⟩ := splitBind h
      obtain ⟨_,_,h⟩ := splitBind h
      simp at h
  · simp at h

set_option maxHeartbeats 600000 in
private theorem floorError (x y : Z) (hy : valid y) (nz : value y ≠ 0) (run : Exec) {e}
    (h : cedar_arithmetic.integer.arithmetic.Integer.divide_floor x y run = ok (.Err e)) :
    ∃ i, e = .Interrupted i := by
  have test := zero_test y hy nz
  rcases x with ⟨a | ⟨s,v⟩⟩ <;> rcases y with ⟨b | ⟨t,w⟩⟩
  · obtain ⟨_,_,eq,_⟩ := post (divide_small_spec a b nz run) h; cases eq
  all_goals
    simp only [cedar_arithmetic.integer.arithmetic.Integer.divide_floor,test,bind_ok,Bool.false_eq_true,ite_false] at h
    obtain ⟨_,_,h⟩ := splitBind h
    obtain ⟨_,_,h⟩ := splitBind h
    obtain ⟨⟨_,_⟩,_,h⟩ := splitBind h
    obtain ⟨⟨_,_⟩,_,h⟩ := splitBind h
    obtain ⟨r,_,h⟩ := splitBind h
    cases r with
    | Err i =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        cedar_arithmetic.error.ArithmeticError.Insts.CoreConvertFromInterrupt.from] at h
      exact ⟨i,h.symm⟩
    | Ok p =>
      rcases p with ⟨q,u⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch,alloc.vec.Vec.is_empty] at h
      split_ifs at h <;> repeat' first | (solve | simp at h) | (obtain ⟨_,_,h⟩ := splitBind h)

private theorem ratioError (x y : Q) (hy : Normal y) (nz : ratValue y ≠ 0) (run : Exec) {e}
    (h : cedar_arithmetic.rational.Rational.divide x y run = ok (.Err e)) :
    ∃ i, e = .Interrupted i := by
  unfold cedar_arithmetic.rational.Rational.divide at h
  obtain ⟨r,hr,h⟩ := splitBind h
  obtain ⟨_,rfl,_⟩ := post (reciprocal_spec y hy nz) hr
  simp [core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨u,_,h⟩ := splitBind h
  cases u with
  | Ok => simp at h
  | Err i =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      cedar_arithmetic.error.ArithmeticError.Insts.CoreConvertFromInterrupt.from] at h
    exact ⟨i,h.symm⟩
theorem zSearchError {n : Nat} {o : Order} (m : M) (c : Z) (ds : Buf ZS) (run : Exec)
    (hd : ∀ d ∈ ds.val, zRep n o (zValue n d) d ∧ zValue n d ≠ 0) {e}
    (h : integer.core.first_division m c ds run = ok (.Err e)) : ResourceError e := by
  unfold integer.core.first_division integer.core.first_division_loop at h
  obtain ⟨i,h⟩ := exitBody h
  simp only [integer.core.first_division_loop.body] at h
  split at h
  · have il : i.val < ds.val.length := by scalar_tac
    obtain ⟨rep,nz⟩ := hd _ (List.getElem_mem il)
    have pos : (0#usize).val < ds.val[i.val].terms.val.length := by
      simp; apply List.length_pos_of_ne_nil; intro z; exact nz (by simp [zValue,z,sparse])
    obtain ⟨_,tc,ne⟩ := rep.2.2.1.1 _ (List.getElem_mem pos)
    simp only [sliceGet _ _ il,vecReadOk _ _ pos,bind_ok,uncurry] at h
    obtain ⟨d,_,h⟩ := splitBind h
    cases d with
    | none => obtain ⟨_,_,h⟩ := splitBind h; simp at h
    | some =>
      obtain ⟨r,hr,h⟩ := splitBind h
      cases r with
      | Err =>
        obtain ⟨i,rfl⟩ := floorError c _ tc ne run hr
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          error.PolynomialError.Insts.CoreConvertFromArithmeticError.from] at h
        subst e; trivial
      | Ok p =>
        rcases p with ⟨_,_⟩
        simp [core.result.Result.Insts.CoreOpsTry.branch] at h
        obtain ⟨_,_,h⟩ := splitBind h
        split at h
        · simp at h
        · obtain ⟨_,_,h⟩ := splitBind h; simp at h
  · simp at h

theorem zScaleError {n : Nat} {o : Order} {x : ZS} {m : M} {c : Z} {run : Exec}
    (hx : zRep n o (zValue n x) x) (hm : validMonomial n m) {e}
    (h : integer.core.MultivariateIntegerPolynomial.multiply_by_term x m c run = ok (.Err e)) : ResourceError e := by
  unfold integer.core.MultivariateIntegerPolynomial.multiply_by_term at h
  obtain ⟨k,hk,h⟩ := splitBind h
  have eq : k = x.variable_count := by
    have := monomialVariableCount _ _ hk; have := hx.1; have := hm.1; scalar_tac
  simp only [eq,bne_self_eq_false,Bool.false_eq_true,ite_false] at h
  obtain ⟨b,_,h⟩ := splitBind h
  cases b with
  | true => simp [integer.core.MultivariateIntegerPolynomial.with_terms] at h
  | false =>
    simp only [Bool.false_eq_true,ite_false,integer.core.MultivariateIntegerPolynomial.multiply_by_term_loop] at h
    obtain ⟨⟨v,i⟩,h⟩ := exitBody h
    simp only [integer.core.MultivariateIntegerPolynomial.multiply_by_term_loop.body] at h
    split at h
    · have il : i.val < x.terms.val.length := by scalar_tac
      simp only [vecReadOk _ _ il,bind_ok,uncurry] at h
      obtain ⟨p,hp,h⟩ := splitBind h
      cases p with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        subst e; exact powerError (hx.2.2.1.1 _ (List.getElem_mem il)).1 hm hp
      | Ok =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
        obtain ⟨r,_,h⟩ := splitBind h
        cases r with
        | Err =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            error.PolynomialError.Insts.CoreConvertFromInterrupt.from] at h
          subst e; trivial
        | Ok =>
          simp only [bind_ok] at h
          obtain ⟨_,_,h⟩ := splitBind h
          obtain ⟨_,_,h⟩ := splitBind h
          simp at h
    · simp [integer.core.MultivariateIntegerPolynomial.with_terms] at h

theorem zSubtractError {n : Nat} {o : Order} {x y : ZS}
    (hx : zRep n o (zValue n x) x) (hy : zRep n o (zValue n y) y) {e}
    (h : integer.core.MultivariateIntegerPolynomial.subtract x y = ok (.Err e)) : ResourceError e := by
  simp [integer.core.MultivariateIntegerPolynomial.subtract,zRing hx hy,
    core.result.Result.Insts.CoreOpsTry.branch,integer.core.MultivariateIntegerPolynomial.with_terms] at h
  obtain ⟨r,_,h⟩ := splitBind h
  simp at h

theorem qSearchError {n : Nat} {o : Order} (m : M) (c : Q) (ds : Buf QS) (run : Exec)
    (hd : ∀ d ∈ ds.val, qRep n o (qValue n d) d ∧ qValue n d ≠ 0) {e}
    (h : rational.core.first_division m c ds run = ok (.Err e)) : ResourceError e := by
  unfold rational.core.first_division rational.core.first_division_loop at h
  obtain ⟨i,h⟩ := exitBody h
  simp only [rational.core.first_division_loop.body] at h
  split at h
  · have il : i.val < ds.val.length := by scalar_tac
    obtain ⟨rep,nz⟩ := hd _ (List.getElem_mem il)
    have pos : (0#usize).val < ds.val[i.val].terms.val.length := by
      simp; apply List.length_pos_of_ne_nil; intro z; exact nz (by simp [qValue,z,sparse])
    obtain ⟨_,tc,ne⟩ := rep.2.2.1.1 _ (List.getElem_mem pos)
    simp only [sliceGet _ _ il,vecReadOk _ _ pos,bind_ok,uncurry] at h
    obtain ⟨d,_,h⟩ := splitBind h
    cases d with
    | none => obtain ⟨_,_,h⟩ := splitBind h; simp at h
    | some =>
      obtain ⟨r,hr,h⟩ := splitBind h
      cases r with
      | Err =>
        obtain ⟨i,rfl⟩ := ratioError c _ tc ne run hr
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          error.PolynomialError.Insts.CoreConvertFromArithmeticError.from] at h
        subst e; trivial
      | Ok => simp [core.result.Result.Insts.CoreOpsTry.branch] at h
  · simp at h

theorem qScaleError {n : Nat} {o : Order} {x : QS} {m : M} {c : Q} {run : Exec}
    (hx : qRep n o (qValue n x) x) (hm : validMonomial n m) {e}
    (h : rational.core.MultivariateRationalPolynomial.multiply_by_term x m c run = ok (.Err e)) : ResourceError e := by
  unfold rational.core.MultivariateRationalPolynomial.multiply_by_term at h
  obtain ⟨k,hk,h⟩ := splitBind h
  have eq : k = x.variable_count := by
    have := monomialVariableCount _ _ hk; have := hx.1; have := hm.1; scalar_tac
  simp only [eq,bne_self_eq_false,Bool.false_eq_true,ite_false] at h
  obtain ⟨b,_,h⟩ := splitBind h
  cases b with
  | true => simp [rational.core.MultivariateRationalPolynomial.with_terms] at h
  | false =>
    simp only [Bool.false_eq_true,ite_false,rational.core.MultivariateRationalPolynomial.multiply_by_term_loop] at h
    obtain ⟨⟨v,i⟩,h⟩ := exitBody h
    simp only [rational.core.MultivariateRationalPolynomial.multiply_by_term_loop.body] at h
    split at h
    · have il : i.val < x.terms.val.length := by scalar_tac
      simp only [vecReadOk _ _ il,bind_ok,uncurry] at h
      obtain ⟨p,hp,h⟩ := splitBind h
      cases p with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        subst e; exact powerError (hx.2.2.1.1 _ (List.getElem_mem il)).1 hm hp
      | Ok =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
        obtain ⟨r,_,h⟩ := splitBind h
        cases r with
        | Err =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            error.PolynomialError.Insts.CoreConvertFromInterrupt.from] at h
          subst e; trivial
        | Ok =>
          simp only [bind_ok] at h
          obtain ⟨_,_,h⟩ := splitBind h
          obtain ⟨_,_,h⟩ := splitBind h
          simp at h
    · simp [rational.core.MultivariateRationalPolynomial.with_terms] at h

theorem qSubtractError {n : Nat} {o : Order} {x y : QS} {run : Exec}
    (hx : qRep n o (qValue n x) x) (hy : qRep n o (qValue n y) y) {e}
    (h : rational.core.MultivariateRationalPolynomial.subtract x y run = ok (.Err e)) : ResourceError e := by
  simp [rational.core.MultivariateRationalPolynomial.subtract,qRing hx hy,
    core.result.Result.Insts.CoreOpsTry.branch,rational.core.MultivariateRationalPolynomial.with_terms] at h
  obtain ⟨r,_,h⟩ := splitBind h
  cases r with
  | Ok => simp at h
  | Err =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      error.PolynomialError.Insts.CoreConvertFromInterrupt.from] at h
    subst e; trivial

end Cedar.Verified.Poly.Multivariate
