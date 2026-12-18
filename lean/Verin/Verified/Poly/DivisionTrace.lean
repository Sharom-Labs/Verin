module

public import Verin.Verified.Poly.Multivariate
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! The algebraic obligations of sparse division follow from the trace.
    In particular a moved term cannot later be changed by another step:
    every surviving power is strictly below the old head in the chosen order.
    This works over ℤ as well as ℚ; eligibility can depend on the coefficient. -/
public section
namespace Verin.Verified.Poly.Multivariate

variable {n : Nat} {o : Order} {a b c : Power n}

private theorem lexTrans (h : lexLT a b) (g : lexLT b c) : lexLT a c := by
  obtain ⟨i, hi, li⟩ := h
  obtain ⟨j, hj, lj⟩ := g
  rcases lt_trichotomy i j with h | rfl | h
  · exact ⟨i, hi.trans_eq (lj i h), fun k hk => (li k hk).trans (lj k (hk.trans h))⟩
  · exact ⟨i, hi.trans hj, fun k hk => (li k hk).trans (lj k hk)⟩
  · exact ⟨j, (li j h).trans_lt hj, fun k hk => (li k (hk.trans h)).trans (lj k hk)⟩

private theorem revTrans (h : grevlexTieLT a b) (g : grevlexTieLT b c) : grevlexTieLT a c := by
  obtain ⟨i, hi, li⟩ := h
  obtain ⟨j, hj, lj⟩ := g
  rcases lt_trichotomy i j with h | rfl | h
  · exact ⟨j, hj.trans_eq (li j h).symm, fun k hk => (li k (h.trans hk)).trans (lj k hk)⟩
  · exact ⟨i, hj.trans hi, fun k hk => (li k hk).trans (lj k hk)⟩
  · exact ⟨i, (lj i h).symm.trans_lt hi, fun k hk => (li k hk).trans (lj k (h.trans hk))⟩

theorem lt_transitive (h : lt o a b) (g : lt o b c) : lt o a c := by
  cases o <;> simp only [lt] at *
  · exact lexTrans h g
  all_goals
    rcases h with h | ⟨h, h'⟩ <;> rcases g with g | ⟨g, g'⟩
    · exact .inl (h.trans g)
    · exact .inl (h.trans_eq g)
    · exact .inl (h.trans_lt g)
    · exact .inr ⟨h.trans g, by first | exact lexTrans h' g' | exact revTrans h' g'⟩

theorem lt_irreflexive (o : Order) (a : Power n) : ¬ lt o a a := by
  cases o <;> simp [lt, lexLT, grevlexTieLT]

theorem lt_shift (d : Power n) (h : lt o a b) : lt o (d + a) (d + b) := by
  have shift (x : Power n) : degree (d + x) = degree d + degree x := by
    simp [degree, Finset.sum_add_distrib]
  cases o <;> simpa [lt, shift, lexLT, grevlexTieLT] using h

variable {R : Type} [CommRing R] {eligible : R → R → Prop}
  {ds qs : List (Polynomial n R)} {f r : Polynomial n R}

private theorem subtractHead {m : Power n} (hf : leading o f m) (g : Polynomial n R)
    (hc : g.coeff m = f.coeff m) (hg : ∀ k ∈ g.support, k = m ∨ lt o k m) :
    ∀ k ∈ (f - g).support, lt o k m := by
  intro k hk
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub] at hk
  have ne : k ≠ m := by rintro rfl; exact hk (sub_eq_zero.mpr hc.symm)
  by_cases h : k ∈ f.support
  · exact (hf.2 k h).resolve_left ne
  have h' : k ∈ g.support := by
    by_contra hh
    rw [MvPolynomial.notMem_support_iff.mp h, MvPolynomial.notMem_support_iff.mp hh, sub_zero] at hk
    exact hk rfl
  exact (hg k h').resolve_left ne

private theorem reduceHead {m k d : Power n} {g : Polynomial n R} {x : R}
    (hf : leading o f m) (hg : leading o g k) (hm : d + k = m)
    (hx : x * g.coeff k = f.coeff m) :
    ∀ j ∈ (f - MvPolynomial.monomial d x * g).support, lt o j m := by
  subst m
  apply subtractHead hf _ (by rw [MvPolynomial.coeff_monomial_mul, hx])
  intro j hj
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hj)
  obtain rfl : u = d := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu)
  rcases hg.2 v hv with rfl | h
  · exact .inl rfl
  · exact .inr (lt_shift _ h)

private theorem moveHead {m : Power n} (hf : leading o f m) :
    ∀ j ∈ (f - MvPolynomial.monomial m (f.coeff m)).support, lt o j m := by
  apply subtractHead hf _ (by simp)
  exact fun _ h => .inl (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h))

/-- All terms of the remainder lie under some term of the dividend. -/
theorem DivisionTrace.bounded (t : DivisionTrace eligible o ds f qs r) :
    ∀ j ∈ r.support, ∃ m ∈ f.support, j = m ∨ lt o j m := by
  induction t with
  | done => simp
  | reduce f r qs i m k delta x hf hg _ hm _ hx _ ih =>
    intro j hj
    obtain ⟨u, hu, h⟩ := ih j hj
    have h' := reduceHead hf hg hm hx u hu
    exact ⟨m, hf.1, .inr (h.elim (fun e => e ▸ h') (fun l => lt_transitive l h'))⟩
  | move f r qs m hf _ _ ih =>
    intro j hj
    refine ⟨m, hf.1, ?_⟩
    rcases Finset.mem_union.mp (MvPolynomial.support_add hj) with hr | hm
    · obtain ⟨u, hu, h⟩ := ih j hr
      have h' := moveHead hf u hu
      exact .inr (h.elim (fun e => e ▸ h') (fun l => lt_transitive l h'))
    · exact .inl (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm))

theorem DivisionTrace.irreducible (t : DivisionTrace eligible o ds f qs r) :
    irreducibleRemainder eligible o ds r := by
  induction t with
  | done => simp [irreducibleRemainder]
  | reduce _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | move f r qs m hf skip tail ih =>
    have fresh : m ∉ r.support := by
      intro h
      obtain ⟨j, hj, eq | ltj⟩ := tail.bounded m h
      · subst j; exact lt_irreflexive o m (moveHead hf m hj)
      · exact lt_irreflexive o m (lt_transitive ltj (moveHead hf j hj))
    intro j hj d hd k hk
    rw [show (r + MvPolynomial.monomial m (f.coeff m)).coeff j =
        r.coeff j + (MvPolynomial.monomial m (f.coeff m)).coeff j by simp,
      MvPolynomial.coeff_monomial]
    by_cases e : m = j
    · subst j
      rw [ite_eq_left rfl, MvPolynomial.notMem_support_iff.mp fresh, zero_add]
      exact fun h => skip d hd ⟨k, hk, h⟩
    · rw [ite_eq_right e, add_zero]
      apply ih j _ d hd k hk
      rcases Finset.mem_union.mp (MvPolynomial.support_add hj) with h | h
      · exact h
      · exact (e (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h)).symm).elim

private theorem modifyProduct (t : Polynomial n R) (i : Nat) (hi : i < ds.length)
    (len : qs.length = ds.length) :
    ((qs.modify i (· + t)).zipWith (· * ·) ds).sum =
      (qs.zipWith (· * ·) ds).sum + t * ds[i] := by
  induction ds generalizing qs i with
  | nil => simp at hi
  | cons d ds ih =>
    cases qs with
    | nil => simp at len
    | cons q qs =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      cases i with
      | zero => simp [List.modify, add_mul, add_right_comm]
      | succ i =>
        have h := ih (qs := qs) i (Nat.lt_of_succ_lt_succ hi) len
        simpa [List.modify, add_assoc] using congrArg (q * d + ·) h

/-- Quotient updates preserve the multiply-back invariant, including
    the correspondence between divisor positions and quotient positions. -/
theorem DivisionTrace.multiplyBack (t : DivisionTrace eligible o ds f qs r) :
    qs.length = ds.length ∧ f = (qs.zipWith (· * ·) ds).sum + r := by
  induction t with
  | done =>
    refine ⟨by simp, ?_⟩
    induction ds with
    | nil => simp
    | cons d ds ih => simpa [List.replicate_succ] using ih
  | reduce f r qs i m k delta x _ _ _ _ _ _ _ ih =>
    refine ⟨by simpa using ih.1, ?_⟩
    rw [modifyProduct _ _ i.isLt ih.1, add_right_comm]
    exact (sub_eq_iff_eq_add.mp ih.2)
  | move f r qs m _ _ _ ih =>
    exact ⟨ih.1, by rw [← add_assoc]; exact sub_eq_iff_eq_add.mp ih.2⟩

/-- Once the extracted loop delivers represented outputs and a trace,
    no separate quotient or normal-form oracle is needed. -/
theorem divisionFromTrace {P : Type} {read : P → Polynomial n R} {rep : P → Prop}
    {a rem : P} {divisors quotients : List P}
    (hq : ∀ q ∈ quotients, rep q) (hr : rep rem)
    (trace : DivisionTrace eligible o (divisors.map read) (read a) (quotients.map read) (read rem)) :
    dividesWithRemainder read rep eligible o a divisors quotients rem := by
  obtain ⟨len, eq⟩ := trace.multiplyBack
  exact ⟨by simpa using len, hq, hr, by simpa [List.zipWith_map_left, List.zipWith_map_right] using eq,
    trace.irreducible, trace⟩

end Verin.Verified.Poly.Multivariate
