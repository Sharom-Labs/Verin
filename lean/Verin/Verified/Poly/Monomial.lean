module

public import Verin.Verified.Poly.Multivariate
public import Mathlib.Algebra.BigOperators.Fin

public section
namespace Verin.Verified.Poly.Multivariate
open Aeneas Std Result ControlFlow verin_polynomials.multivariate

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

private theorem sumEntries (xs : List U32) :
    ∑ i : Fin xs.length, entry xs i.val = (xs.map UScalar.val).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Fin.sum_univ_succ]
    simp [entry]

theorem totalDegree {n : Nat} {m : M} {d : U64} (hm : validMonomial n m)
    (h : monomial.Monomial.total_degree m = ok d) : d.val = degree (power n m) := by
  unfold monomial.Monomial.total_degree at h
  obtain ⟨s, hs, h⟩ := bindOk h
  have e := totalLoop s 0#u64 0#usize d h
  rw [implExponents hs] at e
  obtain ⟨hl, _⟩ := hm
  subst hl
  simp only [degree, powerEntry]
  rw [sumEntries]
  simpa using e

/-- What a three-way comparison of two exponent vectors of length `n` says
when the first differing position decides, scanning from the left. -/
def lexResult (f g : Nat → Nat) (n : Nat) : Ordering → Prop
  | .lt => ∃ k < n, f k < g k ∧ ∀ j < k, f j = g j
  | .eq => ∀ j < n, f j = g j
  | .gt => ∃ k < n, g k < f k ∧ ∀ j < k, f j = g j

private theorem lexLoop (l r : Aeneas.Std.Slice U32) (n : Nat) (hl : l.val.length = n)
    (hr : r.val.length = n) (i : Usize) (pre : ∀ j < i.val, entry l.val j = entry r.val j)
    (o : Ordering) (h : monomial.compare_lexicographic_loop l r i = ok o) :
    lexResult (entry l.val) (entry r.val) n o := by
  unfold monomial.compare_lexicographic_loop at h
  rw [loop] at h
  simp only [monomial.compare_lexicographic_loop.body] at h
  by_cases hi : i < Slice.len l
  · have hi' : i < Slice.len r := by scalar_tac
    simp only [hi, hi', ite_true, Std.bind_assoc] at h
    obtain ⟨x, hx, h⟩ := bindOk h
    obtain ⟨y, hy, h⟩ := bindOk h
    obtain ⟨_, ex⟩ := readSlice hx
    obtain ⟨hin, ey⟩ := readSlice hy
    have hin' : i.val < n := by omega
    by_cases hxy : x < y
    · simp only [hxy, ite_true, bind_ok, ok.injEq] at h
      subst h
      exact ⟨i.val, hin', by rw [ex, ey]; scalar_tac, pre⟩
    by_cases hyx : x > y
    · simp only [hxy, hyx, ite_true, ite_false, bind_ok, ok.injEq] at h
      subst h
      exact ⟨i.val, hin', by rw [ex, ey]; scalar_tac, pre⟩
    simp only [hxy, hyx, ite_false, Std.bind_assoc] at h
    obtain ⟨j, hj, h⟩ := bindOk h
    have hj' : j.val = i.val + 1 := by simpa using addOk hj
    have same : x.val = y.val := by scalar_tac
    refine lexLoop l r n hl hr j ?_ o (by
      unfold monomial.compare_lexicographic_loop
      simpa only [monomial.compare_lexicographic_loop.body, bind_ok] using h)
    intro k hk
    rcases Nat.lt_or_ge k i.val with hk' | hk'
    · exact pre k hk'
    · have : k = i.val := by omega
      subst this
      rw [ex, ey, same]
  · simp only [hi, ite_false, lift, bind_ok, ok.injEq] at h
    subst h
    have hi' : n ≤ i.val := by scalar_tac
    have : l.len.val = r.len.val := by scalar_tac
    simp only [core.cmp.impls.OrdUsize.cmp, this, compare_self, lexResult]
    intro j hj
    exact pre j (by omega)
termination_by n - i.val
decreasing_by omega

/-- The same with the last differing position deciding, and the sense
reversed: a larger exponent there makes the vector smaller. -/
def revResult (f g : Nat → Nat) (n : Nat) : Ordering → Prop
  | .lt => ∃ k < n, g k < f k ∧ ∀ j, k < j → j < n → f j = g j
  | .eq => ∀ j < n, f j = g j
  | .gt => ∃ k < n, f k < g k ∧ ∀ j, k < j → j < n → f j = g j

private theorem revLoop (l r : Aeneas.Std.Slice U32) (n : Nat) (hl : l.val.length = n)
    (hr : r.val.length = n) (res : Ordering) (i : Usize)
    (preEq : res = .eq → ∀ j, i.val ≤ j → j < n → entry l.val j = entry r.val j)
    (preNe : res ≠ .eq → revResult (entry l.val) (entry r.val) n res)
    (o : Ordering) (h : monomial.Monomial.compare_loop l r res i = ok o) :
    revResult (entry l.val) (entry r.val) n o := by
  unfold monomial.Monomial.compare_loop at h
  rw [loop] at h
  simp only [monomial.Monomial.compare_loop.body] at h
  have finish : (res = .eq → i.val = 0) → res = o → revResult (entry l.val) (entry r.val) n o := by
    rintro zero rfl
    by_cases e : res = .eq
    · subst e
      intro j hj
      exact preEq rfl j (by simp [zero rfl]) hj
    · exact preNe e
  by_cases hpos : i > 0#usize
  · cases res with
    | lt => simp [hpos] at h; exact finish (fun e => by cases e) h
    | gt => simp [hpos] at h; exact finish (fun e => by cases e) h
    | eq =>
      simp only [hpos, ite_true, Std.bind_assoc, bind_ok] at h
      obtain ⟨k, hk, h⟩ := bindOk h
      have hk' := subOk hk
      obtain ⟨x, hx, h⟩ := bindOk h
      obtain ⟨y, hy, h⟩ := bindOk h
      obtain ⟨_, ex⟩ := readSlice hx
      obtain ⟨hin, ey⟩ := readSlice hy
      have hkn : k.val < n := by omega
      have klt : k.val + 1 = i.val := by simpa using hk'.symm
      have rest : ∀ j, k.val < j → j < n → entry l.val j = entry r.val j :=
        fun j hj hjn => preEq rfl j (by omega) hjn
      by_cases hxy : x < y
      · simp only [hxy, ite_true, bind_ok] at h
        refine revLoop l r n hl hr .gt k (fun e => by cases e) (fun _ => ?_) o (by
          unfold monomial.Monomial.compare_loop
          simpa only [monomial.Monomial.compare_loop.body] using h)
        exact ⟨k.val, hkn, by rw [ex, ey]; exact hxy, rest⟩
      by_cases hyx : x > y
      · simp only [hxy, hyx, ite_true, ite_false, bind_ok] at h
        refine revLoop l r n hl hr .lt k (fun e => by cases e) (fun _ => ?_) o (by
          unfold monomial.Monomial.compare_loop
          simpa only [monomial.Monomial.compare_loop.body] using h)
        exact ⟨k.val, hkn, by rw [ex, ey]; exact hyx, rest⟩
      simp only [hxy, hyx, ite_false, bind_ok] at h
      have same : x.val = y.val := Nat.le_antisymm (Nat.not_lt.mp hyx) (Nat.not_lt.mp hxy)
      refine revLoop l r n hl hr .eq k (fun _ j hj hjn => ?_) (fun e => absurd rfl e) o (by
        unfold monomial.Monomial.compare_loop
        simpa only [monomial.Monomial.compare_loop.body] using h)
      rcases Nat.lt_or_ge k.val j with hj' | hj'
      · exact rest j hj' hjn
      · have : j = k.val := by omega
        subst this
        rw [ex, ey, same]
  · simp only [hpos, ite_false, bind_ok] at h
    exact finish (fun _ => by scalar_tac) (by simpa using h)
termination_by i.val
decreasing_by all_goals omega

private theorem lexSpec {n : Nat} {a b : M} {out : Ordering}
    (r : lexResult (entry (exponents a)) (entry (exponents b)) n out) :
    match out with
    | .lt => lexLT (power n a) (power n b)
    | .eq => power n a = power n b
    | .gt => lexLT (power n b) (power n a) := by
  cases out with
  | lt =>
    obtain ⟨k, hk, lt, pre⟩ := r
    exact ⟨⟨k, hk⟩, by simpa [powerEntry] using lt,
      fun j hj => by simpa [powerEntry] using pre j.val hj⟩
  | eq => exact Finsupp.ext fun i => by simpa [powerEntry] using r i.val i.2
  | gt =>
    obtain ⟨k, hk, lt, pre⟩ := r
    exact ⟨⟨k, hk⟩, by simpa [powerEntry] using lt,
      fun j hj => by simpa [powerEntry] using (pre j.val hj).symm⟩

private theorem revSpec {n : Nat} {a b : M} {out : Ordering}
    (r : revResult (entry (exponents a)) (entry (exponents b)) n out) :
    match out with
    | .lt => grevlexTieLT (power n a) (power n b)
    | .eq => power n a = power n b
    | .gt => grevlexTieLT (power n b) (power n a) := by
  cases out with
  | lt =>
    obtain ⟨k, hk, lt, pre⟩ := r
    exact ⟨⟨k, hk⟩, by simpa [powerEntry] using lt,
      fun j hj => by simpa [powerEntry] using pre j.val hj j.2⟩
  | eq => exact Finsupp.ext fun i => by simpa [powerEntry] using r i.val i.2
  | gt =>
    obtain ⟨k, hk, lt, pre⟩ := r
    exact ⟨⟨k, hk⟩, by simpa [powerEntry] using lt,
      fun j hj => by simpa [powerEntry] using (pre j.val hj j.2).symm⟩

private theorem lexCompare {n : Nat} {a b : M} (ha : validMonomial n a) (hb : validMonomial n b)
    {out : Ordering} (h : (do
      let s ← monomial.Monomial.impl.exponents a
      let s1 ← monomial.Monomial.impl.exponents b
      monomial.compare_lexicographic s s1) = ok out) :
    lexResult (entry (exponents a)) (entry (exponents b)) n out := by
  obtain ⟨s, hs, h⟩ := bindOk h
  obtain ⟨s1, hs1, h⟩ := bindOk h
  have e := implExponents hs
  have e1 := implExponents hs1
  have r := lexLoop s s1 n (by rw [e]; exact ha.1) (by rw [e1]; exact hb.1) 0#usize
    (fun j hj => by simp at hj) out h
  rwa [e, e1] at r

/-- The extracted monomial comparison agrees with the specified order, for
all three orders. -/
theorem monomialCompare (n : Nat) (o : Order) (a b : M) : monomialCompareSpec n o a b := by
  intro ha hb out h
  cases o with
  | Lexicographic =>
    simp only [monomial.Monomial.compare] at h
    have := lexSpec (lexCompare ha hb h)
    cases out <;> simpa [lt] using this
  | GradedLexicographic =>
    simp only [monomial.Monomial.compare] at h
    obtain ⟨d, hd, h⟩ := bindOk h
    obtain ⟨d1, hd1, h⟩ := bindOk h
    have e := totalDegree ha hd
    have e1 := totalDegree hb hd1
    by_cases c : d < d1
    · simp only [c, ite_true, ok.injEq] at h
      subst h
      exact .inl (by rw [← e, ← e1]; exact c)
    by_cases c' : d > d1
    · simp only [c, c', ite_true, ite_false, ok.injEq] at h
      subst h
      exact .inl (by rw [← e, ← e1]; exact c')
    simp only [c, c', ite_false] at h
    have same : degree (power n a) = degree (power n b) := by
      rw [← e, ← e1]; exact Nat.le_antisymm (Nat.not_lt.mp c') (Nat.not_lt.mp c)
    have := lexSpec (lexCompare ha hb h)
    cases out
    · exact .inr ⟨same, this⟩
    · exact this
    · exact .inr ⟨same.symm, this⟩
  | GradedReverseLexicographic =>
    simp only [monomial.Monomial.compare] at h
    obtain ⟨d, hd, h⟩ := bindOk h
    obtain ⟨d1, hd1, h⟩ := bindOk h
    have e := totalDegree ha hd
    have e1 := totalDegree hb hd1
    by_cases c : d < d1
    · simp only [c, ite_true, ok.injEq] at h
      subst h
      exact .inl (by rw [← e, ← e1]; exact c)
    by_cases c' : d > d1
    · simp only [c, c', ite_true, ite_false, ok.injEq] at h
      subst h
      exact .inl (by rw [← e, ← e1]; exact c')
    simp only [c, c', ite_false] at h
    have same : degree (power n a) = degree (power n b) := by
      rw [← e, ← e1]; exact Nat.le_antisymm (Nat.not_lt.mp c') (Nat.not_lt.mp c)
    obtain ⟨s, hs, h⟩ := bindOk h
    obtain ⟨s1, hs1, h⟩ := bindOk h
    simp only [lift, bind_ok] at h
    have es := implExponents hs
    have es1 := implExponents hs1
    have ls : s.val.length = n := by rw [es]; exact ha.1
    have ls1 : s1.val.length = n := by rw [es1]; exact hb.1
    have r := revLoop s s1 n ls ls1 .eq _
      (fun _ j hj hjn => absurd hjn (by simp [ls, ls1] at hj; omega))
      (fun e => absurd rfl e) out h
    rw [es, es1] at r
    have := revSpec r
    cases out
    · exact .inr ⟨same, this⟩
    · exact this
    · exact .inr ⟨same.symm, this⟩

private theorem okOfSpec {α : Type} {x : Result α} {p : α → Prop} (s : x ⦃ p ⦄) {y : α}
    (h : x = ok y) : p y := by
  rw [h] at s
  simpa [WP.spec_ok] using s

private theorem zerosBack {n : Usize} {p : M} (hp : monomial.Monomial.zeros n = ok p)
    {s : Aeneas.Std.Slice U32} {back : Aeneas.Std.Slice U32 → M}
    (h : monomial.Monomial.exponents_mut p = ok (s, back)) :
    s.val.length = n.val ∧ ∀ s' : Aeneas.Std.Slice U32, s'.val.length = n.val →
      validMonomial n.val (back s') ∧ exponents (back s') = s'.val := by
  unfold monomial.Monomial.zeros at hp
  split at hp
  · rename_i big
    obtain ⟨v, hv, hp⟩ := bindOk hp
    simp only [ok.injEq] at hp
    subst hp
    have lv := okOfSpec (alloc.vec.from_elem_global_spec core.clone.CloneU32 0#u32 n (by rfl)) hv
    simp only [monomial.Monomial.exponents_mut, lift, alloc.vec.Vec.deref_mut, bind_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have big' : 7 < n.val := by simpa [monomial.INLINE] using big
    refine ⟨by have := congrArg List.length lv.1; simpa [alloc.vec.Vec.val] using this, ?_⟩
    intro s' hs'
    exact ⟨⟨by simpa [exponents, alloc.vec.Vec.val] using hs', big'⟩, by simp [exponents, alloc.vec.Vec.val]⟩
  · rename_i small
    simp only [lift, bind_ok, ok.injEq] at hp
    subst hp
    simp only [monomial.Monomial.exponents_mut, lift, bind_ok] at h
    obtain ⟨⟨s0, b0⟩, hb, h⟩ := bindOk h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have small' : n.val ≤ 7 := by
      have : ¬ 7 < n.val := by simpa [monomial.INLINE] using small
      omega
    have cn : (UScalar.cast UScalarTy.U8 n).val = n.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    have cn' : (UScalar.cast UScalarTy.Usize (UScalar.cast UScalarTy.U8 n)).val = n.val := by
      rw [U8.cast_Usize_val_eq, cn]
    have spec := okOfSpec (Array.index_mut_SliceIndexRangeToUsizeSlice _ _
      (by simp only [UScalar.le_equiv, cn']; simpa using small')) hb
    simp only [WP.uncurry', cn'] at spec
    obtain ⟨_, len, back⟩ := spec
    refine ⟨len, fun s' hs' => ?_⟩
    have e : exponents ⟨.Inline (UScalar.cast UScalarTy.U8 n) (b0 s')⟩ = s'.val := by
      simp only [exponents, back, cn, Array.repeat_val, List.setSlice!]
      have m : min s'.val.length (7#usize : Usize).val = s'.val.length :=
        Nat.min_eq_left (by simp; omega)
      simp only [List.take_zero, List.nil_append, List.length_replicate, Nat.sub_zero, m,
        Nat.zero_add]
      rw [← hs', List.take_length]
      exact List.take_left' rfl
    exact ⟨⟨by rw [e, hs'], by simp only [cn]; exact small'⟩, e⟩

private theorem multiplyLoop (back : Aeneas.Std.Slice U32 → M) (l r : Aeneas.Std.Slice U32) (n : Nat)
    (hl : l.val.length = n) (hr : r.val.length = n)
    (backOk : ∀ s' : Aeneas.Std.Slice U32, s'.val.length = n →
      validMonomial n (back s') ∧ exponents (back s') = s'.val)
    (s : Aeneas.Std.Slice U32) (hs : s.val.length = n) (i : Usize)
    (pre : ∀ j < i.val, entry s.val j = entry l.val j + entry r.val j) (m : M)
    (h : monomial.Monomial.multiply_loop back l r s i = ok (.Ok m)) :
    validMonomial n m ∧ ∀ j < n, entry (exponents m) j = entry l.val j + entry r.val j := by
  unfold monomial.Monomial.multiply_loop at h
  rw [loop] at h
  simp only [monomial.Monomial.multiply_loop.body] at h
  by_cases hi : i < Slice.len l
  · simp only [hi, ite_true, Std.bind_assoc] at h
    obtain ⟨x, hx, h⟩ := bindOk h
    obtain ⟨y, hy, h⟩ := bindOk h
    obtain ⟨_, ex⟩ := readSlice hx
    obtain ⟨hin, ey⟩ := readSlice hy
    simp only [lift, bind_ok] at h
    have sum := U32.checked_add_bv_spec x y
    cases hc : U32.checked_add x y with
    | none => simp [hc] at h
    | some z =>
      rw [hc] at sum
      simp only [hc, Std.bind_assoc] at h
      obtain ⟨s', hs', h⟩ := bindOk h
      obtain ⟨j, hj, h⟩ := bindOk h
      have hj' : j.val = i.val + 1 := by simpa using addOk hj
      have upd := okOfSpec (Slice.update_spec s i z (by simp; omega)) hs'
      subst upd
      have len : (s.set i z).val.length = n := by simp [Slice.set_val_eq, hs]
      refine multiplyLoop back l r n hl hr backOk _ len j ?_ m (by
        unfold monomial.Monomial.multiply_loop
        simpa only [monomial.Monomial.multiply_loop.body, lift, bind_ok] using h)
      intro k hk
      rcases Nat.lt_or_ge k i.val with hk' | hk'
      · rw [← pre k hk']
        simp [entry, Slice.set_val_eq, Nat.ne_of_gt hk']
      · have : k = i.val := by omega
        subst this
        have iln : i.val < n := by omega
        rw [ex, ey, ← sum.2.1]
        simp [entry, Slice.set_val_eq, hs, iln]
  · simp only [hi, ite_false, bind_ok] at h
    have e := Result.ok_injective h
    simp only [core.result.Result.Ok.injEq] at e
    subst e
    obtain ⟨valid, ex⟩ := backOk s hs
    refine ⟨valid, fun j hj => ?_⟩
    rw [ex]
    exact pre j (by scalar_tac)
termination_by n - i.val
decreasing_by omega

/-- The extracted monomial product adds exponents and keeps the
representation valid; exponent overflow is reported as an error. -/
theorem monomialMultiply (n : Nat) (a b : M) : monomialMultiplySpec n a b := by
  intro ha hb out h
  unfold monomial.Monomial.multiply at h
  obtain ⟨l, hl, h⟩ := bindOk h
  obtain ⟨r, hr, h⟩ := bindOk h
  have el := implExponents hl
  have er := implExponents hr
  have ll : l.val.length = n := by rw [el]; exact ha.1
  have lr : r.val.length = n := by rw [er]; exact hb.1
  have same : Slice.len l = Slice.len r := by scalar_tac
  simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
  obtain ⟨p, hp, h⟩ := bindOk h
  obtain ⟨⟨s, back⟩, hb', h⟩ := bindOk h
  have z := zerosBack hp hb'
  have lenr : (Slice.len r).val = n := by simp [lr]
  rw [lenr] at z
  obtain ⟨valid, entries⟩ := multiplyLoop back l r n ll lr z.2 s z.1 0#usize
    (fun j hj => by simp at hj) out h
  refine ⟨valid, Finsupp.ext fun i => ?_⟩
  rw [Finsupp.add_apply, powerEntry, powerEntry, powerEntry, entries i.val i.2, el, er]

/-- The exponent accessor returns exactly the live exponents, inline or heap. -/
theorem monomialExponents (m : M) : exponentsSpec m := fun _ h => implExponents h

theorem monomialVariableCount (m : M) : variableCountSpec m := by
  intro out h
  unfold monomial.Monomial.variable_count at h
  obtain ⟨s, hs, h⟩ := bindOk h
  simp only [ok.injEq] at h
  subst h
  simp [← implExponents hs]

theorem monomialTotalDegree (n : Nat) (m : M) : totalDegreeSpec n m :=
  fun hm _ h => totalDegree hm h

private theorem dividesLoop (l r : Aeneas.Std.Slice U32) (n : Nat) (hl : l.val.length = n)
    (hr : r.val.length = n) (i : Usize) (pre : ∀ j < i.val, entry l.val j ≤ entry r.val j)
    (b : Bool) (h : monomial.Monomial.divides_loop l r i = ok b) :
    b = true ↔ ∀ j < n, entry l.val j ≤ entry r.val j := by
  unfold monomial.Monomial.divides_loop at h
  rw [loop] at h
  simp only [monomial.Monomial.divides_loop.body] at h
  by_cases hi : i < Slice.len l
  · simp only [hi, ite_true, Std.bind_assoc] at h
    obtain ⟨x, hx, h⟩ := bindOk h
    obtain ⟨y, hy, h⟩ := bindOk h
    obtain ⟨_, ex⟩ := readSlice hx
    obtain ⟨hin, ey⟩ := readSlice hy
    by_cases big : x > y
    · simp only [big, ite_true, bind_ok, ok.injEq] at h
      subst h
      simp only [Bool.false_eq_true, false_iff, not_forall, _root_.not_le]
      exact ⟨i.val, by omega, by rw [ex, ey]; exact big⟩
    · simp only [big, ite_false, Std.bind_assoc] at h
      obtain ⟨j, hj, h⟩ := bindOk h
      have hj' : j.val = i.val + 1 := by simpa using addOk hj
      refine dividesLoop l r n hl hr j ?_ b (by
        unfold monomial.Monomial.divides_loop
        simpa only [monomial.Monomial.divides_loop.body, bind_ok] using h)
      intro k hk
      rcases Nat.lt_or_ge k i.val with hk' | hk'
      · exact pre k hk'
      · have : k = i.val := by omega
        subst this
        rw [ex, ey]
        exact Nat.not_lt.mp big
  · simp only [hi, ite_false, bind_ok, ok.injEq] at h
    subst h
    simp only [true_iff]
    intro j hj
    exact pre j (by scalar_tac)
termination_by n - i.val
decreasing_by omega

/-- Exponent-wise divisibility test. -/
theorem monomialDivides (n : Nat) (a b : M) : monomialDividesSpec n a b := by
  intro ha hb out h
  unfold monomial.Monomial.divides at h
  obtain ⟨l, hl, h⟩ := bindOk h
  obtain ⟨r, hr, h⟩ := bindOk h
  have el := implExponents hl
  have er := implExponents hr
  have ll : l.val.length = n := by rw [el]; exact ha.1
  have lr : r.val.length = n := by rw [er]; exact hb.1
  have same : Slice.len l = Slice.len r := by scalar_tac
  simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
  rw [dividesLoop l r n ll lr 0#usize (fun j hj => by simp at hj) out h, el, er]
  constructor
  · intro all i
    simpa [powerEntry] using all i.val i.2
  · intro all j hj
    simpa [powerEntry] using all ⟨j, hj⟩

private theorem divideLoop (l r : Aeneas.Std.Slice U32) (n : Nat)
    (hl : l.val.length = n) (hr : r.val.length = n)
    (s : Aeneas.Std.Slice U32) (hs : s.val.length = n) (i : Usize)
    (pre : ∀ j < i.val, entry s.val j + entry r.val j = entry l.val j) (out : Aeneas.Std.Slice U32)
    (h : monomial.Monomial.divide_loop l r s i = ok out) :
    out.val.length = n ∧ ∀ j < n, entry out.val j + entry r.val j = entry l.val j := by
  unfold monomial.Monomial.divide_loop at h
  rw [loop] at h
  simp only [monomial.Monomial.divide_loop.body] at h
  by_cases hi : i < Slice.len l
  · simp only [hi, ite_true, Std.bind_assoc] at h
    obtain ⟨x, hx, h⟩ := bindOk h
    obtain ⟨y, hy, h⟩ := bindOk h
    obtain ⟨_, ex⟩ := readSlice hx
    obtain ⟨hin, ey⟩ := readSlice hy
    obtain ⟨z, hz, h⟩ := bindOk h
    have dz := subOk hz
    obtain ⟨s', hs', h⟩ := bindOk h
    obtain ⟨j, hj, h⟩ := bindOk h
    have hj' : j.val = i.val + 1 := by simpa using addOk hj
    have upd := okOfSpec (Slice.update_spec s i z (by simp; omega)) hs'
    subst upd
    have len : (s.set i z).val.length = n := by simp [Slice.set_val_eq, hs]
    refine divideLoop l r n hl hr _ len j ?_ out (by
      unfold monomial.Monomial.divide_loop
      simpa only [monomial.Monomial.divide_loop.body, bind_ok] using h)
    intro k hk
    rcases Nat.lt_or_ge k i.val with hk' | hk'
    · rw [← pre k hk']
      simp [entry, Slice.set_val_eq, Nat.ne_of_gt hk']
    · have : k = i.val := by omega
      subst this
      have iln : i.val < n := by omega
      rw [ex, ey, dz]
      simp [entry, Slice.set_val_eq, hs, iln]
  · simp only [hi, ite_false, bind_ok, ok.injEq] at h
    subst h
    exact ⟨hs, fun j hj => pre j (by scalar_tac)⟩
termination_by n - i.val
decreasing_by omega

/-- Exact monomial division: the quotient exponents, or `none` exactly when
the divisor does not divide. -/
theorem monomialDivide (n : Nat) (a b : M) : monomialDivideSpec n a b := by
  intro ha hb out h
  unfold monomial.Monomial.divide at h
  obtain ⟨d, hd, h⟩ := bindOk h
  have dv := monomialDivides n b a hb ha d hd
  cases d
  · simp only [Bool.false_eq_true, ite_false, ok.injEq] at h
    subst h
    intro hdiv
    exact absurd (dv.mpr hdiv) (by simp)
  · simp only [ite_true] at h
    obtain ⟨l, hl, h⟩ := bindOk h
    obtain ⟨r, hr, h⟩ := bindOk h
    have el := implExponents hl
    have er := implExponents hr
    have ll : l.val.length = n := by rw [el]; exact ha.1
    have lr : r.val.length = n := by rw [er]; exact hb.1
    obtain ⟨p, hp, h⟩ := bindOk h
    obtain ⟨⟨s, back⟩, hb', h⟩ := bindOk h
    obtain ⟨e, he, h⟩ := bindOk h
    simp only [ok.injEq] at h
    subst h
    have z := zerosBack hp hb'
    have lenl : (Slice.len l).val = n := by simp [ll]
    rw [lenl] at z
    obtain ⟨elen, entries⟩ := divideLoop l r n ll lr s z.1 0#usize (fun j hj => by simp at hj) e he
    obtain ⟨valid, ex⟩ := z.2 e elen
    refine ⟨valid, Finsupp.ext fun i => ?_⟩
    rw [Finsupp.add_apply, powerEntry, powerEntry, powerEntry, ex, ← el, ← er]
    exact entries i.val i.2

/-- `zeros` builds the valid zero exponent vector of the requested arity. -/
theorem monomialZeros (n : Usize) : zeroExponentsSpec n := by
  intro m hp
  unfold monomial.Monomial.zeros at hp
  split at hp
  · rename_i big
    obtain ⟨v, hv, hp⟩ := bindOk hp
    simp only [ok.injEq] at hp
    subst hp
    have lv := okOfSpec (alloc.vec.from_elem_global_spec core.clone.CloneU32 0#u32 n (by rfl)) hv
    have big' : 7 < n.val := by simpa [monomial.INLINE] using big
    have ev : exponents ⟨.Heap v⟩ = List.replicate n.val 0#u32 := by
      simpa [exponents, alloc.vec.Vec.val] using lv.1
    refine ⟨⟨by rw [ev]; simp, big'⟩, Finsupp.ext fun i => ?_⟩
    rw [powerEntry, ev]
    simp [entry, i.2]
  · rename_i small
    simp only [lift, bind_ok, ok.injEq] at hp
    subst hp
    have small' : n.val ≤ 7 := by
      have : ¬ 7 < n.val := by simpa [monomial.INLINE] using small
      omega
    have cn : (UScalar.cast UScalarTy.U8 n).val = n.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    have ev : exponents ⟨.Inline (UScalar.cast UScalarTy.U8 n) (Array.repeat 7#usize 0#u32)⟩ =
        List.replicate n.val 0#u32 := by
      simp only [exponents, cn, Array.repeat_val]
      rw [List.take_replicate]
      congr 1
      exact Nat.min_eq_left (by simp; omega)
    refine ⟨⟨by rw [ev]; simp, by simp only [cn]; exact small'⟩, Finsupp.ext fun i => ?_⟩
    rw [powerEntry, ev]
    simp [entry, i.2]

end Verin.Verified.Poly.Multivariate
