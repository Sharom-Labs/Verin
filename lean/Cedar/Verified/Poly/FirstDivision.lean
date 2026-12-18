module

public import Cedar.Verified.Poly.Merge
public import Cedar.Verified.Poly.Monomial
public import Cedar.Verified.Poly.Leading
public import Cedar.Verified.Floor

/-! The divisor search of the integer division loop: it returns the first
    divisor whose leading term divides the current leading term with an exact
    coefficient quotient, or reports that none does. Conditional on partial
    correctness of floor division, like the other coefficient premises. -/
public section
namespace Cedar.Verified.Poly.Multivariate
open Aeneas Std Result ControlFlow cedar_polynomials.multivariate

/-- Partial correctness of the integer floor division. -/
@[expose] def zFloorPartial (run : Exec) : Prop :=
  ∀ a b q r, valid a → valid b → value b ≠ 0 →
    cedar_arithmetic.integer.arithmetic.Integer.divide_floor a b run = ok (.Ok (q, r)) →
    valid q ∧ valid r ∧ floorLaw (value a) (value b) (value q) (value r)

theorem floorExact {a b q r : Int} (_nz : b ≠ 0) (h : floorLaw a b q r) : r = 0 ↔ b ∣ a := by
  obtain ⟨e, bound⟩ := h
  constructor
  · intro hr
    subst hr
    exact ⟨q, by rw [← e]; ring⟩
  · intro d
    have dr : b ∣ r := by
      have : r = a - q * b := by omega
      rw [this]
      exact dvd_sub d (dvd_mul_left b q)
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dr
    omega

/-- The implementation-level reduction test against one divisor. -/
@[expose] def reducible (n : Nat) (m : M) (c : Z) (d : ZS) : Prop :=
  ∃ t, d.terms.val.head? = some t ∧ divides (power n t.1) (power n m) ∧ value t.2 ∣ value c

private theorem bindOk {α β : Type} {x : Result α} {k : α → Result β} {y : β}
    (h : Aeneas.Std.bind x k = ok y) : ∃ a, x = ok a ∧ k a = ok y := by
  cases x <;> simp_all

private theorem succOk {i j : Usize} (h : (i + 1#usize : Result Usize) = ok j) : j.val = i.val + 1 := by
  have e := UScalar.add_equiv i 1#usize
  rw [h] at e
  simpa using e.2.1

private theorem vecRead {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  have s : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i
      ⦃ x => x = v.val[i.val] ⦄ := by
    step
    assumption
  cases eq : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i <;>
    simp [eq, WP.spec_ok, WP.spec_vis, WP.spec_div] at s ⊢
  exact s

private theorem dividesOfSum {n : Nat} {a b c : Power n} (h : a + b = c) : divides b c := by
  intro i
  rw [← h, Finsupp.add_apply]
  omega

/-- Result of the divisor search. -/
@[expose] def firstFound (n : Nat) (m : M) (c : Z) (ds : List ZS) :
    Option (Usize × M × Z) → Prop
  | none => ∀ j (hj : j < ds.length), ¬ reducible n m c ds[j]
  | some (k, q, e) => ∃ hk : k.val < ds.length,
      (∀ j (hj : j < k.val), ¬ reducible n m c ds[j]) ∧
      ∃ t, ds[k.val].terms.val.head? = some t ∧ validMonomial n q ∧
        power n q + power n t.1 = power n m ∧ valid e ∧ value e * value t.2 = value c

theorem firstDivisionLoop (n : Nat) (o : Order) (m : M) (c : Z) (hm : validMonomial n m)
    (hc : valid c) (ds : Aeneas.Std.Slice ZS)
    (hds : ∀ d ∈ ds.val, d.terms.val ≠ [] ∧ canonical value valid n o d.terms.val)
    (run : Exec) (floor : zFloorPartial run) (i : Usize)
    (pre : ∀ j, j < i.val → ∀ (hl : j < ds.val.length), ¬ reducible n m c ds.val[j])
    {out : Option (Usize × M × Z)}
    (h : integer.core.first_division_loop m c ds run i = ok (.Ok out)) :
    firstFound n m c ds.val out := by
  unfold integer.core.first_division_loop at h
  rw [loop] at h
  simp only [integer.core.first_division_loop.body] at h
  by_cases hi : i < Slice.len ds
  · have il : i.val < ds.val.length := by scalar_tac
    simp only [hi, ite_true, Std.bind_assoc, sliceGet ds i il, bind_ok] at h
    obtain ⟨nonempty, canon⟩ := hds _ (List.getElem_mem il)
    have h0 : (0#usize).val < (ds.val[i.val]).terms.val.length := by
      simp; exact List.length_pos_of_ne_nil nonempty
    rw [vecRead _ _ h0] at h
    simp only [bind_ok, Aeneas.Std.uncurry, Std.bind_assoc] at h
    set t := (ds.val[i.val]).terms.val[(0#usize).val] with ht
    have tmem : t ∈ (ds.val[i.val]).terms.val := List.getElem_mem h0
    obtain ⟨tm, tc, tnz⟩ := canon.1 t tmem
    have head : (ds.val[i.val]).terms.val.head? = some t := by
      rw [ht]; simp [List.head?_eq_getElem?]
    obtain ⟨d, hd, h⟩ := bindOk h
    have dv := monomialDivide n m t.1 hm tm d hd
    have next : ∀ j : Usize, (i + 1#usize : Result Usize) = ok j → ¬ reducible n m c ds.val[i.val] →
        integer.core.first_division_loop m c ds run j = ok (.Ok out) → firstFound n m c ds.val out := by
      intro j hj nr hl
      have jv := succOk hj
      refine firstDivisionLoop n o m c hm hc ds hds run floor j ?_ hl
      intro k hk kl
      rcases Nat.lt_or_ge k i.val with lt | ge
      · exact pre k lt kl
      · have : k = i.val := by omega
        subst this
        exact nr
    cases d with
    | none =>
      simp only [Std.bind_assoc] at h
      obtain ⟨j, hj, h⟩ := bindOk h
      simp only [bind_ok] at h
      refine next j hj ?_ (by
        unfold integer.core.first_division_loop
        simpa only [integer.core.first_division_loop.body, Aeneas.Std.uncurry] using h)
      rintro ⟨u, hu, du, -⟩
      rw [head, Option.some.injEq] at hu
      subst hu
      exact dv du
    | some q =>
      obtain ⟨qm, qe⟩ := dv
      simp only [Std.bind_assoc] at h
      obtain ⟨r, hr, h⟩ := bindOk h
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        obtain ⟨v, -, h⟩ := bindOk h
        simp at h
      | Ok val =>
        obtain ⟨k, rest⟩ := val
        obtain ⟨vk, vr, law⟩ := floor c t.2 k rest hc tc tnz hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Std.bind_assoc] at h
        rw [zero_eq _ vr, bind_ok] at h
        by_cases z : value rest = 0
        · simp only [z, decide_true, ite_true, bind_ok, ok.injEq,
            core.result.Result.Ok.injEq] at h
          subst h
          refine ⟨il, fun j hj => pre j hj (by omega), t, head, qm, qe, vk, ?_⟩
          have := law.1
          rw [z] at this
          omega
        · simp only [z, decide_false, Bool.false_eq_true, ite_false, Std.bind_assoc] at h
          obtain ⟨j, hj, h⟩ := bindOk h
          simp only [bind_ok] at h
          refine next j hj ?_ (by
            unfold integer.core.first_division_loop
            simpa only [integer.core.first_division_loop.body, Aeneas.Std.uncurry,
              core.result.Result.Insts.CoreOpsTry.branch] using h)
          rintro ⟨u, hu, -, du⟩
          rw [head, Option.some.injEq] at hu
          subst hu
          exact z ((floorExact tnz law).mpr du)
  · simp only [hi, ite_false, bind_ok, ok.injEq, core.result.Result.Ok.injEq] at h
    subst h
    intro j hj
    exact pre j (by scalar_tac) hj
termination_by ds.val.length - i.val
decreasing_by omega

/-- The divisor search returns the first divisor whose leading term reduces
the given term (monomial divisibility and exact coefficient quotient), with
that quotient, or `none` when no divisor does. -/
theorem firstDivision (n : Nat) (o : Order) (m : M) (c : Z) (hm : validMonomial n m)
    (hc : valid c) (ds : Aeneas.Std.Slice ZS)
    (hds : ∀ d ∈ ds.val, d.terms.val ≠ [] ∧ canonical value valid n o d.terms.val)
    (run : Exec) (floor : zFloorPartial run) {out : Option (Usize × M × Z)}
    (h : integer.core.first_division m c ds run = ok (.Ok out)) :
    firstFound n m c ds.val out :=
  firstDivisionLoop n o m c hm hc ds hds run floor 0#usize (fun j hj => by simp at hj) h

theorem leadingUnique {R : Type} [CommRing R] {p : Polynomial n R} {k k' : Power n}
    (h : leading o p k) (h' : leading o p k') : k = k' := by
  rcases h'.2 k h.1 with e | lt1
  · exact e
  rcases h.2 k' h'.1 with e | lt2
  · exact e.symm
  exact absurd (lt_transitive lt1 lt2) (lt_irreflexive o k)

/-- The implementation's reduction test is the contract's `canReduce` for
integer divisibility of the leading coefficients. -/
theorem reducibleIff (n : Nat) (o : Order) (m : M) (c : Z) (d : ZS) (f : Polynomial n ℤ)
    (fc : f.coeff (power n m) = value c) (nonempty : d.terms.val ≠ [])
    (canon : canonical value valid n o d.terms.val) :
    reducible n m c d ↔ canReduce (· ∣ ·) o f (power n m) (zValue n d) := by
  obtain ⟨t, ts, e⟩ := List.exists_cons_of_ne_nil nonempty
  have lead := canonicalLeading (e ▸ canon)
  simp only [zValue, e] at lead ⊢
  constructor
  · rintro ⟨u, hu, du, cu⟩
    simp only [e, List.head?_cons, Option.some.injEq] at hu
    subst hu
    exact ⟨_, lead.1, du, by rw [lead.2, fc]; exact cu⟩
  · rintro ⟨k, hk, dk, ck⟩
    have := leadingUnique hk lead.1
    subst this
    refine ⟨t, by simp [e], dk, ?_⟩
    rw [lead.2, fc] at ck
    exact ck

end Cedar.Verified.Poly.Multivariate
