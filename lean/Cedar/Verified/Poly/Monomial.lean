module

public import Cedar.Verified.Poly.Multivariate

public section
namespace Cedar.Verified.Poly.Multivariate
open Aeneas Std Result ControlFlow cedar_polynomials.multivariate

private theorem bindOk {α β : Type} {x : Result α} {k : α → Result β} {y : β}
    (h : Aeneas.Std.bind x k = ok y) : ∃ a, x = ok a ∧ k a = ok y := by
  cases x <;> simp_all

theorem implExponents {m : M} {s : Aeneas.Std.Slice U32} (h : monomial.Monomial.impl.exponents m = ok s) :
    s.val = exponents m := by
  rcases m with ⟨e⟩
  cases e with
  | Inline live xs =>
    simp only [monomial.Monomial.impl.exponents] at h
    obtain ⟨i, hi, h⟩ := bindOk h
    simp [core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
    simp only [lift, ok.injEq] at hi
    subst hi
    split at h
    · simp only [ok.injEq] at h
      subst h
      simp [exponents, Slice.from_val]
    · simp at h
  | Heap xs =>
    simp [monomial.Monomial.impl.exponents] at h
    subst h
    simp [exponents, alloc.vec.Vec.deref, alloc.vec.Vec.val]

/-- The value `power` reads at position `j` of an exponent list. -/
def entry (xs : List U32) (j : Nat) : Nat := (xs[j]?.map UScalar.val).getD 0

theorem powerEntry (n : Nat) (m : M) (i : Fin n) : power n m i = entry (exponents m) i.val := by
  simp [power, entry]

private theorem readSlice {s : Aeneas.Std.Slice U32} {i : Usize} {x : U32}
    (h : Slice.index_usize s i = ok x) : i.val < s.val.length ∧ entry s.val i.val = x.val := by
  unfold Slice.index_usize at h
  rw [Slice.getElem?_Usize_eq] at h
  split at h
  · simp at h
  · rename_i y hy
    simp only [ok.injEq] at h
    subst h
    exact ⟨(List.getElem?_eq_some_iff.mp hy).1, by simp [entry, hy]⟩

private theorem addOk {ty : UScalarTy} {x y z : UScalar ty} (h : (x + y : Result (UScalar ty)) = ok z) :
    z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  exact e.2.1

private theorem subOk {ty : UScalarTy} {x y z : UScalar ty} (h : (x - y : Result (UScalar ty)) = ok z) :
    x.val = z.val + y.val := by
  have e := UScalar.sub_equiv x y
  rw [h] at e
  exact e.2.1

private theorem entrySum (xs : List U32) (i : Nat) :
    ((xs.drop i).map UScalar.val).sum = entry xs i + ((xs.drop (i + 1)).map UScalar.val).sum := by
  rcases Nat.lt_or_ge i xs.length with hi | hi
  · rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons]
    simp only [entry, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  · simp [entry, List.drop_eq_nil_of_le hi, List.drop_eq_nil_of_le (Nat.le_succ_of_le hi),
      List.getElem?_eq_none hi]

private theorem totalLoop (xs : Aeneas.Std.Slice U32) (t : U64) (i : Usize) (d : U64)
    (h : monomial.Monomial.total_degree_loop xs t i = ok d) :
    d.val = t.val + ((xs.val.drop i.val).map UScalar.val).sum := by
  unfold monomial.Monomial.total_degree_loop at h
  rw [loop] at h
  simp only [monomial.Monomial.total_degree_loop.body] at h
  by_cases hi : i < xs.len
  · simp only [hi, ite_true, Std.bind_assoc] at h
    obtain ⟨x, hx, h⟩ := bindOk h
    simp only [lift, bind_ok] at h
    obtain ⟨t', ht, h⟩ := bindOk h
    obtain ⟨j, hj, h⟩ := bindOk h
    have hj' : j.val = i.val + 1 := by simpa using addOk hj
    have hi' : i.val < xs.val.length := by scalar_tac
    have ih := totalLoop xs t' j d (by unfold monomial.Monomial.total_degree_loop; simpa only [monomial.Monomial.total_degree_loop.body, lift, bind_ok] using h)
    obtain ⟨_, hx'⟩ := readSlice hx
    rw [ih, addOk ht, addOk hj, entrySum _ i.val, hx']
    simp
    omega
  · simp only [hi, ite_false, bind_ok] at h
    simp only [ok.injEq] at h
    subst h
    have : xs.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by xs.val.length - i.val
decreasing_by omega

end Cedar.Verified.Poly.Multivariate
