module
public import Cedar.Verified.Poly.RationalReturn
public section
namespace Cedar.Verified.Poly.Multivariate
open Aeneas Std Result ControlFlow cedar_polynomials.multivariate Returned

/-- The implementation-level reduction test against one divisor. -/
@[expose] def qReducible (n : Nat) (m : M) (_c : Q) (d : QS) : Prop :=
  ∃ t, d.terms.val.head? = some t ∧ divides (power n t.1) (power n m) ∧ True

private theorem succOk {i j : Usize} (h : (i + 1#usize : Result Usize) = ok j) : j.val = i.val + 1 := by
  have e := UScalar.add_equiv i 1#usize
  rw [h] at e
  simpa using e.2.1

theorem vecReadOk {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  have s : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i
      ⦃ x => x = v.val[i.val] ⦄ := by
    step
    assumption
  cases eq : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i <;>
    simp [eq, WP.spec_ok, WP.spec_vis, WP.spec_div] at s ⊢
  exact s

/-- Result of the divisor search. -/
@[expose] def qFirstFound (n : Nat) (m : M) (c : Q) (ds : List QS) :
    Option (Usize × M × Q) → Prop
  | none => ∀ j (hj : j < ds.length), ¬ qReducible n m c ds[j]
  | some (k, q, e) => ∃ hk : k.val < ds.length,
      (∀ j (hj : j < k.val), ¬ qReducible n m c ds[j]) ∧
      ∃ t, ds[k.val].terms.val.head? = some t ∧ validMonomial n q ∧
        power n q + power n t.1 = power n m ∧ Normal e ∧ ratValue e * ratValue t.2 = ratValue c

theorem qFirstDivisionLoop (n : Nat) (o : Order) (m : M) (c : Q) (hm : validMonomial n m)
    (hc : Normal c) (ds : Aeneas.Std.Slice QS)
    (hds : ∀ d ∈ ds.val, d.terms.val ≠ [] ∧ canonical ratValue Normal n o d.terms.val)
    (run : Exec) (i : Usize)
    (pre : ∀ j, j < i.val → ∀ (hl : j < ds.val.length), ¬ qReducible n m c ds.val[j])
    {out : Option (Usize × M × Q)}
    (h : rational.core.first_division_loop m c ds run i = ok (.Ok out)) :
    qFirstFound n m c ds.val out := by
  unfold rational.core.first_division_loop at h
  rw [loop] at h
  simp only [rational.core.first_division_loop.body] at h
  by_cases hi : i < Slice.len ds
  · have il : i.val < ds.val.length := by scalar_tac
    simp only [hi, ite_true, Std.bind_assoc, sliceGet ds i il, bind_ok] at h
    obtain ⟨nonempty, canon⟩ := hds _ (List.getElem_mem il)
    have h0 : (0#usize).val < (ds.val[i.val]).terms.val.length := by
      simp; exact List.length_pos_of_ne_nil nonempty
    rw [vecReadOk _ _ h0] at h
    simp only [bind_ok, Aeneas.Std.uncurry, Std.bind_assoc] at h
    set t := (ds.val[i.val]).terms.val[(0#usize).val] with ht
    have tmem : t ∈ (ds.val[i.val]).terms.val := List.getElem_mem h0
    obtain ⟨tm, tc, tnz⟩ := canon.1 t tmem
    have head : (ds.val[i.val]).terms.val.head? = some t := by
      rw [ht]; simp [List.head?_eq_getElem?]
    obtain ⟨d, hd, h⟩ := splitBind h
    have dv := monomialDivide n m t.1 hm tm d hd
    have next : ∀ j : Usize, (i + 1#usize : Result Usize) = ok j → ¬ qReducible n m c ds.val[i.val] →
        rational.core.first_division_loop m c ds run j = ok (.Ok out) → qFirstFound n m c ds.val out := by
      intro j hj nr hl
      have jv := succOk hj
      refine qFirstDivisionLoop n o m c hm hc ds hds run j ?_ hl
      intro k hk kl
      rcases Nat.lt_or_ge k i.val with lt | ge
      · exact pre k lt kl
      · have : k = i.val := by omega
        subst this
        exact nr
    cases d with
    | none =>
      simp only [Std.bind_assoc] at h
      obtain ⟨j, hj, h⟩ := splitBind h
      simp only [bind_ok] at h
      refine next j hj ?_ (by
        unfold rational.core.first_division_loop
        simpa only [rational.core.first_division_loop.body, Aeneas.Std.uncurry] using h)
      rintro ⟨u, hu, du, -⟩
      rw [head, Option.some.injEq] at hu
      subst hu
      exact dv du
    | some q =>
      obtain ⟨qm, qe⟩ := dv
      simp only [Std.bind_assoc] at h
      obtain ⟨r, hr, h⟩ := splitBind h
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        obtain ⟨v, -, h⟩ := splitBind h
        simp at h
      | Ok val =>
        obtain ⟨vk,ek⟩ := qDivideOk _ _ _ hc tc tnz run hr
        simp [core.result.Result.Insts.CoreOpsTry.branch] at h
        subst out
        exact ⟨il, fun j hj => pre j hj (by omega), t, head, qm, qe, vk, by rw [ek, div_mul_cancel₀ _ tnz]⟩
  · simp only [hi, ite_false, bind_ok, ok.injEq, core.result.Result.Ok.injEq] at h
    subst h
    intro j hj
    exact pre j (by scalar_tac) hj
termination_by ds.val.length - i.val
decreasing_by omega

theorem qFirstDivision (n : Nat) (o : Order) (m : M) (c : Q) (hm : validMonomial n m)
    (hc : Normal c) (ds : Aeneas.Std.Slice QS)
    (hds : ∀ d ∈ ds.val, d.terms.val ≠ [] ∧ canonical ratValue Normal n o d.terms.val)
    (run : Exec) {out : Option (Usize × M × Q)}
    (h : rational.core.first_division m c ds run = ok (.Ok out)) :
    qFirstFound n m c ds.val out :=
  qFirstDivisionLoop n o m c hm hc ds hds run 0#usize (fun j hj => by simp at hj) h

theorem qReducibleIff (n : Nat) (o : Order) (m : M) (c : Q) (d : QS) (f : Polynomial n ℚ)
    (nonempty : d.terms.val ≠ [])
    (canon : canonical ratValue Normal n o d.terms.val) :
    qReducible n m c d ↔ canReduce (fun _ _ => True) o f (power n m) (qValue n d) := by
  obtain ⟨t, ts, e⟩ := List.exists_cons_of_ne_nil nonempty
  have lead := canonicalLeading (e ▸ canon)
  simp only [qValue, e] at lead ⊢
  constructor
  · rintro ⟨u, hu, du, cu⟩
    simp only [e, List.head?_cons, Option.some.injEq] at hu
    subst hu
    exact ⟨_, lead.1, du, cu⟩
  · rintro ⟨k, hk, dk, ck⟩
    have := leadingUnique hk lead.1
    subst this
    refine ⟨t, by simp [e], dk, ?_⟩
    exact ck

end Cedar.Verified.Poly.Multivariate
