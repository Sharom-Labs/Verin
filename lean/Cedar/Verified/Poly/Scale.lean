module

public import Cedar.Verified.Poly.Monomial
public import Cedar.Verified.Poly.DivisionTrace
public import Cedar.Verified.Poly.Schoolbook

/-! Multiplying a sparse polynomial by one term. The monomial product is the
    proved `monomialMultiply`; the coefficient product is an arithmetic
    primitive whose partial correctness (for every run, with no size or
    readiness assumption) is taken as an explicit premise. -/
public section
namespace Cedar.Verified.Poly.Multivariate
open Aeneas Std Result ControlFlow cedar_polynomials.multivariate

private theorem bindOk {α β : Type} {x : Result α} {k : α → Result β} {y : β}
    (h : Aeneas.Std.bind x k = ok y) : ∃ a, x = ok a ∧ k a = ok y := by
  cases x <;> simp_all

/-- Partial correctness of the integer product: whenever it returns a value,
that value is a valid integer equal to the product. -/
@[expose] def zProductPartial (run : Exec) : Prop :=
  ∀ x y z, valid x → valid y →
    cedar_arithmetic.integer.arithmetic.Integer.multiply x y run = ok (.Ok z) →
    valid z ∧ value z = value x * value y

/-- Partial correctness of the rational product. -/
@[expose] def qProductPartial (run : Exec) : Prop :=
  ∀ x y z, Normal x → Normal y →
    cedar_arithmetic.rational.Rational.multiply x y run = ok (.Ok z) →
    Normal z ∧ ratValue z = ratValue x * ratValue y

/-- How one input term and its output term are related. -/
def scaled {C R : Type} [CommSemiring R] (read : C → R) (ok : C → Prop) (n : Nat) (m : M) (c : R)
    (t u : M × C) : Prop :=
  validMonomial n u.1 ∧ power n u.1 = power n t.1 + power n m ∧ ok u.2 ∧ read u.2 = read t.2 * c

private theorem pushOk {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) :
    w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp only [ok.injEq] at h
    subst h
    simp [alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val]
  · simp at h

private theorem vecRead {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  have s : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i
      ⦃ x => x = v.val[i.val] ⦄ := by
    step
    assumption
  cases eq : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i <;>
    simp [eq, WP.spec_ok, WP.spec_vis, WP.spec_div] at s ⊢
  exact s

private theorem forall₂Mem {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ y ∈ l2, ∃ x ∈ l1, R x y
  | _, _, .nil => by simp
  | _, _, .cons r rest => by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, by simp, r⟩
    · obtain ⟨x, hx, rx⟩ := forall₂Mem rest y hy
      exact ⟨x, by simp [hx], rx⟩

private theorem forall₂Pairwise {α β : Type} {R : α → β → Prop} {P : α → α → Prop} {Q : β → β → Prop}
    (map : ∀ a b a' b', R a a' → R b b' → P a b → Q a' b') :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → l1.Pairwise P → l2.Pairwise Q
  | _, _, .nil, _ => .nil
  | _, _, .cons r rest, hp => by
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨fun y hy => ?_, forall₂Pairwise map rest hp.2⟩
    obtain ⟨x, hx, rx⟩ := forall₂Mem rest y hy
    exact map _ _ _ _ r rx (hp.1 x hx)

theorem scaledSum {C R : Type} [CommSemiring R] {read : C → R} {okC : C → Prop} {n : Nat} {m : M} {c : R}
    {src out : List (M × C)} (h : List.Forall₂ (scaled read okC n m c) src out) :
    sparse read n out = sparse read n src * MvPolynomial.monomial (power n m) c := by
  induction h with
  | nil => simp [sparse]
  | cons r _ ih =>
    rename_i t u _ _
    obtain ⟨_, pu, _, vu⟩ := r
    simp only [sparse, ih, add_mul, MvPolynomial.monomial_mul_monomial, pu, vu]

theorem scaledCanonical {C R : Type} [CommRing R] [NoZeroDivisors R] {read : C → R} {okC : C → Prop}
    {n : Nat} {o : Order} {m : M} {c : R} (hc : c ≠ 0) {src out : List (M × C)}
    (h : List.Forall₂ (scaled read okC n m c) src out) (hs : canonical read okC n o src) :
    canonical read okC n o out := by
  refine ⟨fun u hu => ?_, forall₂Pairwise ?_ h hs.2⟩
  · obtain ⟨t, ht, vu, _, oku, ru⟩ := forall₂Mem h u hu
    exact ⟨vu, oku, by rw [ru]; exact mul_ne_zero (hs.1 t ht).2.2 hc⟩
  · intro a b a' b' ra rb lab
    rw [ra.2.1, rb.2.1, add_comm (power n b.1), add_comm (power n a.1)]
    exact lt_shift _ lab

private theorem zScaleLoop (n : Nat) (i : Usize) (mo : Order) (v : alloc.vec.Vec (M × Z)) (m : M) (c : Z)
    (run : Exec) (prod : zProductPartial run) (hm : validMonomial n m) (hc : valid c)
    (src : ∀ t ∈ v.val, validMonomial n t.1 ∧ valid t.2)
    (terms : alloc.vec.Vec (M × Z)) (idx : Usize) (out : ZS)
    (h : integer.core.MultivariateIntegerPolynomial.multiply_by_term_loop i mo v m c run terms idx =
      ok (.Ok out)) :
    out.variable_count = i ∧ out.order = mo ∧ ∃ rest, out.terms.val = terms.val ++ rest ∧
      List.Forall₂ (scaled value valid n m (value c)) (v.val.drop idx.val) rest := by
  unfold integer.core.MultivariateIntegerPolynomial.multiply_by_term_loop at h
  rw [loop] at h
  simp only [integer.core.MultivariateIntegerPolynomial.multiply_by_term_loop.body] at h
  by_cases hi : idx < alloc.vec.Vec.len v
  · have hi' : idx.val < v.val.length := by scalar_tac
    simp only [hi, ite_true, vecRead v idx hi', bind_ok] at h
    have ht := src _ (List.getElem_mem hi')
    have hd := List.drop_eq_getElem_cons hi'
    generalize v.val[idx.val] = t at h ht hd
    rcases t with ⟨tm, tc⟩
    simp only [Aeneas.Std.uncurry] at h
    simp only [Std.bind_assoc] at h
    obtain ⟨r, hr, h⟩ := bindOk h
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok mu =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Std.bind_assoc] at h
      obtain ⟨r1, hr1, h⟩ := bindOk h
      cases r1 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          cedar_polynomials.error.PolynomialError.Insts.CoreConvertFromInterrupt.from] at h
      | Ok z =>
        simp only [bind_ok, Std.bind_assoc] at h
        obtain ⟨terms1, hp, h⟩ := bindOk h
        obtain ⟨j, hj, h⟩ := bindOk h
        have hj' : j.val = idx.val + 1 := by
          have e := UScalar.add_equiv idx 1#usize
          rw [hj] at e
          simpa using e.2.1
        have mm := monomialMultiply n _ m ht.1 hm mu hr
        have pz := prod _ c z ht.2 hc hr1
        obtain ⟨e1, e2, rest, er, fr⟩ := zScaleLoop n i mo v m c run prod hm hc src terms1 j out (by
          unfold integer.core.MultivariateIntegerPolynomial.multiply_by_term_loop
          simpa only [integer.core.MultivariateIntegerPolynomial.multiply_by_term_loop.body, bind_ok,
            core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc] using h)
        refine ⟨e1, e2, (mu, z) :: rest, by rw [er, pushOk hp]; simp, ?_⟩
        rw [hd]
        rw [hj'] at fr
        exact .cons ⟨mm.1, mm.2, pz.1, pz.2⟩ fr
  · have hi' : v.val.length ≤ idx.val := by scalar_tac
    simp only [hi, ite_false, bind_ok, integer.core.MultivariateIntegerPolynomial.with_terms] at h
    have e := core.result.Result.Ok.inj (Result.ok_injective h)
    subst e
    exact ⟨rfl, rfl, [], by simp, by simp [List.drop_eq_nil_of_le hi']⟩
termination_by v.val.length - idx.val
decreasing_by omega

/-- Single-term multiplication over ℤ meets its contract, given only partial
correctness of the integer product. -/
theorem zScaleOfProduct (n : Nat) (o : Order) (a : ZS) (m : M) (c : Z) (run : Exec)
    (prod : zProductPartial run) : zScaleSpec n o a m c run := by
  intro ha hm hc out h
  unfold integer.core.MultivariateIntegerPolynomial.multiply_by_term at h
  obtain ⟨k, hk, h⟩ := bindOk h
  by_cases hne : (k != a.variable_count) = true
  · simp [hne] at h
  simp only [hne, Bool.false_eq_true, ite_false, zero_eq c hc, bind_ok] at h
  by_cases hz : value c = 0
  · simp only [hz, decide_true, ite_true, integer.core.MultivariateIntegerPolynomial.with_terms,
      bind_ok] at h
    have e := core.result.Result.Ok.inj (Result.ok_injective h)
    subst e
    simp only [hz, MvPolynomial.monomial_zero, mul_zero]
    exact ⟨ha.1, ha.2.1, by simp [canonical], by simp [zValue, sparse]⟩
  · simp only [hz, decide_false, Bool.false_eq_true, ite_false] at h
    obtain ⟨e1, e2, rest, er, fr⟩ := zScaleLoop n _ _ a.terms m c run prod hm hc
      (fun t ht => ⟨(ha.2.2.1.1 t ht).1, (ha.2.2.1.1 t ht).2.1⟩) _ 0#usize out h
    simp only [alloc.vec.Vec.with_capacity] at er
    have fr' : List.Forall₂ (scaled value valid n m (value c)) a.terms.val rest := by simpa using fr
    have er' : out.terms.val = rest := by simpa using er
    refine ⟨by rw [e1]; exact ha.1, by rw [e2]; exact ha.2.1, ?_, ?_⟩
    · rw [er']
      exact scaledCanonical hz fr' ha.2.2.1
    · simp only [zValue, er']
      exact scaledSum fr'

private theorem qScaleLoop (n : Nat) (i : Usize) (mo : Order) (v : alloc.vec.Vec (M × Q)) (m : M) (c : Q)
    (run : Exec) (prod : qProductPartial run) (hm : validMonomial n m) (hc : Normal c)
    (src : ∀ t ∈ v.val, validMonomial n t.1 ∧ Normal t.2)
    (terms : alloc.vec.Vec (M × Q)) (idx : Usize) (out : QS)
    (h : rational.core.MultivariateRationalPolynomial.multiply_by_term_loop i mo v m c run terms idx =
      ok (.Ok out)) :
    out.variable_count = i ∧ out.order = mo ∧ ∃ rest, out.terms.val = terms.val ++ rest ∧
      List.Forall₂ (scaled ratValue Normal n m (ratValue c)) (v.val.drop idx.val) rest := by
  unfold rational.core.MultivariateRationalPolynomial.multiply_by_term_loop at h
  rw [loop] at h
  simp only [rational.core.MultivariateRationalPolynomial.multiply_by_term_loop.body] at h
  by_cases hi : idx < alloc.vec.Vec.len v
  · have hi' : idx.val < v.val.length := by scalar_tac
    simp only [hi, ite_true, vecRead v idx hi', bind_ok] at h
    have ht := src _ (List.getElem_mem hi')
    have hd := List.drop_eq_getElem_cons hi'
    generalize v.val[idx.val] = t at h ht hd
    rcases t with ⟨tm, tc⟩
    simp only [Aeneas.Std.uncurry] at h
    simp only [Std.bind_assoc] at h
    obtain ⟨r, hr, h⟩ := bindOk h
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok mu =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Std.bind_assoc] at h
      obtain ⟨r1, hr1, h⟩ := bindOk h
      cases r1 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          cedar_polynomials.error.PolynomialError.Insts.CoreConvertFromInterrupt.from] at h
      | Ok z =>
        simp only [bind_ok, Std.bind_assoc] at h
        obtain ⟨terms1, hp, h⟩ := bindOk h
        obtain ⟨j, hj, h⟩ := bindOk h
        have hj' : j.val = idx.val + 1 := by
          have e := UScalar.add_equiv idx 1#usize
          rw [hj] at e
          simpa using e.2.1
        have mm := monomialMultiply n _ m ht.1 hm mu hr
        have pz := prod _ c z ht.2 hc hr1
        obtain ⟨e1, e2, rest, er, fr⟩ := qScaleLoop n i mo v m c run prod hm hc src terms1 j out (by
          unfold rational.core.MultivariateRationalPolynomial.multiply_by_term_loop
          simpa only [rational.core.MultivariateRationalPolynomial.multiply_by_term_loop.body, bind_ok,
            core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc] using h)
        refine ⟨e1, e2, (mu, z) :: rest, by rw [er, pushOk hp]; simp, ?_⟩
        rw [hd]
        rw [hj'] at fr
        exact .cons ⟨mm.1, mm.2, pz.1, pz.2⟩ fr
  · have hi' : v.val.length ≤ idx.val := by scalar_tac
    simp only [hi, ite_false, bind_ok, rational.core.MultivariateRationalPolynomial.with_terms] at h
    have e := core.result.Result.Ok.inj (Result.ok_injective h)
    subst e
    exact ⟨rfl, rfl, [], by simp, by simp [List.drop_eq_nil_of_le hi']⟩
termination_by v.val.length - idx.val
decreasing_by omega

/-- Single-term multiplication over ℚ meets its contract, given only partial
correctness of the rational product. -/
theorem qScaleOfProduct (n : Nat) (o : Order) (a : QS) (m : M) (c : Q) (run : Exec)
    (prod : qProductPartial run) : qScaleSpec n o a m c run := by
  intro ha hm hc out h
  unfold rational.core.MultivariateRationalPolynomial.multiply_by_term at h
  obtain ⟨k, hk, h⟩ := bindOk h
  by_cases hne : (k != a.variable_count) = true
  · simp [hne] at h
  simp only [hne, Bool.false_eq_true, ite_false, qzero c hc, bind_ok] at h
  by_cases hz : ratValue c = 0
  · simp only [hz, decide_true, ite_true, rational.core.MultivariateRationalPolynomial.with_terms,
      bind_ok] at h
    have e := core.result.Result.Ok.inj (Result.ok_injective h)
    subst e
    simp only [hz, MvPolynomial.monomial_zero, mul_zero]
    exact ⟨ha.1, ha.2.1, by simp [canonical], by simp [qValue, sparse]⟩
  · simp only [hz, decide_false, Bool.false_eq_true, ite_false] at h
    obtain ⟨e1, e2, rest, er, fr⟩ := qScaleLoop n _ _ a.terms m c run prod hm hc
      (fun t ht => ⟨(ha.2.2.1.1 t ht).1, (ha.2.2.1.1 t ht).2.1⟩) _ 0#usize out h
    simp only [alloc.vec.Vec.with_capacity] at er
    have fr' : List.Forall₂ (scaled ratValue Normal n m (ratValue c)) a.terms.val rest := by simpa using fr
    have er' : out.terms.val = rest := by simpa using er
    refine ⟨by rw [e1]; exact ha.1, by rw [e2]; exact ha.2.1, ?_, ?_⟩
    · rw [er']
      exact scaledCanonical hz fr' ha.2.2.1
    · simp only [qValue, er']
      exact scaledSum fr'

/-- Schoolbook multiplication over ℤ now needs only the add contract and
partial correctness of the integer product. -/
theorem zMultiplyOfAddProduct {n : Nat} {o : Order} (a b : ZS) (run : Exec)
    (add : ∀ x y, zAddSpec n o x y) (prod : zProductPartial run) : zMultiplySpec n o a b run :=
  zMultiplyOfAddScale a b run add fun m c => zScaleOfProduct n o b m c run prod

/-- Schoolbook multiplication over ℚ now needs only the add contract and
partial correctness of the rational product. -/
theorem qMultiplyOfAddProduct {n : Nat} {o : Order} (a b : QS) (run : Exec)
    (add : ∀ x y, qAddSpec n o x y run) (prod : qProductPartial run) : qMultiplySpec n o a b run :=
  qMultiplyOfAddScale a b run add fun m c => qScaleOfProduct n o b m c run prod

end Cedar.Verified.Poly.Multivariate
