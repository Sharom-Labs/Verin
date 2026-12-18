module

public import Cedar.Verified.Poly.Scale

/-! Sparse addition and subtraction merge two canonical term lists. The
    invariant: the output so far is canonical, every output term is above
    every term not yet read, and its value is the sum (or difference) of the
    prefixes read. -/
public section
namespace Cedar.Verified.Poly.Multivariate
open Aeneas Std Result ControlFlow cedar_polynomials.multivariate

variable {n : Nat} {o : Order} {C R : Type} [CommRing R] {read : C → R} {okC : C → Prop}

/-- Descending order between consecutive canonical terms. -/
abbrev above {C : Type} (n : Nat) (o : Order) (a b : M × C) : Prop := lt o (power n b.1) (power n a.1)

noncomputable def sign {R : Type} [CommRing R] (subtract : Bool) (x : Polynomial n R) : Polynomial n R := if subtract then -x else x

theorem sign_add (s : Bool) (x y : Polynomial n R) : sign s (x + y) = sign s x + sign s y := by
  cases s <;> simp [sign, add_comm]

def MergeInv {C R : Type} [CommRing R] (read : C → R) (okC : C → Prop) (n : Nat) (o : Order) (s : Bool)
    (L R res : List (M × C)) (i j : Nat) : Prop :=
  (∀ t ∈ res, validMonomial n t.1 ∧ okC t.2 ∧ read t.2 ≠ 0) ∧
  res.Pairwise (above n o) ∧
  (∀ r ∈ res, ∀ t ∈ L.drop i ++ R.drop j, lt o (power n t.1) (power n r.1)) ∧
  sparse read n res = sparse read n (L.take i) + sign s (sparse read n (R.take j))

theorem headAbove {L : List (M × C)} (hs : L.Pairwise (above n o)) {i : Nat} (hi : i < L.length) :
    ∀ t ∈ L.drop (i + 1), lt o (power n t.1) (power n L[i].1) := by
  have h := hs.sublist (List.drop_sublist i L)
  rw [List.drop_eq_getElem_cons hi] at h
  exact (List.pairwise_cons.mp h).1

theorem memDropSucc {L : List (M × C)} {i : Nat} {t : M × C} (h : t ∈ L.drop (i + 1)) :
    t ∈ L.drop i := by
  rcases Nat.lt_or_ge i L.length with hi | hi
  · rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_of_mem _ h
  · simp [List.drop_eq_nil_of_le (Nat.le_succ_of_le hi)] at h

theorem takeSucc {L : List (M × C)} {i : Nat} (hi : i < L.length) :
    sparse read n (L.take (i + 1)) = sparse read n (L.take i) + MvPolynomial.monomial (power n L[i].1) (read L[i].2) := by
  rw [List.take_add_one, sparse_append, List.getElem?_eq_getElem hi]
  simp [sparse]

/-- Push a term `u` that is above everything still unread; the caller
    supplies the new value identity. -/
theorem pushStep {s : Bool} {L R res : List (M × C)} {i j i' j' : Nat} (u : M × C)
    (inv : MergeInv read okC n o s L R res i j)
    (hu : validMonomial n u.1 ∧ okC u.2 ∧ read u.2 ≠ 0)
    (below : ∀ r ∈ res, lt o (power n u.1) (power n r.1))
    (rest : ∀ t ∈ L.drop i' ++ R.drop j', lt o (power n t.1) (power n u.1))
    (shrink : ∀ t ∈ L.drop i' ++ R.drop j', t ∈ L.drop i ++ R.drop j)
    (sum : sparse read n res + MvPolynomial.monomial (power n u.1) (read u.2) =
      sparse read n (L.take i') + sign s (sparse read n (R.take j'))) :
    MergeInv read okC n o s L R (res ++ [u]) i' j' := by
  obtain ⟨A, B, C, D⟩ := inv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact A t ht
    · simp at ht; subst ht; exact hu
  · exact List.pairwise_append.mpr ⟨B, by simp, fun a ha b hb => by simp at hb; subst hb; exact below a ha⟩
  · intro r hr t ht
    rcases List.mem_append.mp hr with hr | hr
    · exact C r hr t (shrink t ht)
    · simp at hr; subst hr; exact rest t ht
  · rw [sparse_append, D, ← sum, D]
    simp [sparse]

theorem skipStep {s : Bool} {L R res : List (M × C)} {i j i' j' : Nat}
    (inv : MergeInv read okC n o s L R res i j)
    (shrink : ∀ t ∈ L.drop i' ++ R.drop j', t ∈ L.drop i ++ R.drop j)
    (sum : sparse read n res = sparse read n (L.take i') + sign s (sparse read n (R.take j'))) :
    MergeInv read okC n o s L R res i' j' :=
  ⟨inv.1, inv.2.1, fun r hr t ht => inv.2.2.1 r hr t (shrink t ht), sum⟩

theorem headMem {L : List (M × C)} {i : Nat} (hi : i < L.length) : L[i] ∈ L.drop i := by
  rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_self

theorem dropCases {L : List (M × C)} {i : Nat} {t : M × C} (h : t ∈ L.drop i) :
    ∃ hi : i < L.length, t = L[i] ∨ t ∈ L.drop (i + 1) := by
  rcases Nat.lt_or_ge i L.length with hi | hi
  · rw [List.drop_eq_getElem_cons hi] at h
    exact ⟨hi, List.mem_cons.mp h⟩
  · simp [List.drop_eq_nil_of_le hi] at h

/-- The left head is the larger: copy it. -/
theorem leftStep {s : Bool} {L R res : List (M × C)} {i j : Nat}
    (hL : canonical read okC n o L) (hR : canonical read okC n o R)
    (inv : MergeInv read okC n o s L R res i j) (hi : i < L.length)
    (bigger : ∀ hj : j < R.length, lt o (power n R[j].1) (power n L[i].1)) :
    MergeInv read okC n o s L R (res ++ [L[i]]) (i + 1) j := by
  have hu := hL.1 _ (List.getElem_mem hi)
  refine pushStep L[i] inv hu (fun r hr => inv.2.2.1 r hr _ (List.mem_append_left _ (headMem hi)))
    ?_ ?_ ?_
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact headAbove hL.2 hi t ht
    · obtain ⟨hj, rfl | ht⟩ := dropCases ht
      · exact bigger hj
      · exact lt_transitive (headAbove hR.2 hj t ht) (bigger hj)
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact List.mem_append_left _ (memDropSucc ht)
    · exact List.mem_append_right _ ht
  · rw [inv.2.2.2, takeSucc hi]
    abel

/-- The right head is the larger: copy it, negated when subtracting. -/
theorem rightStep {s : Bool} {L R res : List (M × C)} {i j : Nat}
    (hL : canonical read okC n o L) (hR : canonical read okC n o R)
    (inv : MergeInv read okC n o s L R res i j) (hj : j < R.length)
    (bigger : ∀ hi : i < L.length, lt o (power n L[i].1) (power n R[j].1))
    (c : C) (hc : okC c) (vc : read c = if s then -read R[j].2 else read R[j].2) :
    MergeInv read okC n o s L R (res ++ [(R[j].1, c)]) i (j + 1) := by
  have hu := hR.1 _ (List.getElem_mem hj)
  refine pushStep (R[j].1, c) inv ⟨hu.1, hc, by rw [vc]; split <;> simp [hu.2.2]⟩
    (fun r hr => inv.2.2.1 r hr R[j] (List.mem_append_right _ (headMem hj))) ?_ ?_ ?_
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨hi, rfl | ht⟩ := dropCases ht
      · exact bigger hi
      · exact lt_transitive (headAbove hL.2 hi t ht) (bigger hi)
    · exact headAbove hR.2 hj t ht
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact List.mem_append_left _ ht
    · exact List.mem_append_right _ (memDropSucc ht)
  · rw [inv.2.2.2, takeSucc hj, sign_add, vc]
    cases s <;> simp [sign] <;> abel

/-- Equal heads: combine them, dropping a cancelled term. -/
theorem equalStep [DecidableEq R] {s : Bool} {L R res : List (M × C)} {i j : Nat}
    (hL : canonical read okC n o L) (hR : canonical read okC n o R)
    (inv : MergeInv read okC n o s L R res i j) (hi : i < L.length) (hj : j < R.length)
    (same : power n L[i].1 = power n R[j].1)
    (c : C) (hc : okC c) (vc : read c = read L[i].2 + if s then -read R[j].2 else read R[j].2) :
    MergeInv read okC n o s L R (if read c = 0 then res else res ++ [(L[i].1, c)]) (i + 1) (j + 1) := by
  have hu := hL.1 _ (List.getElem_mem hi)
  have shrink : ∀ t ∈ L.drop (i + 1) ++ R.drop (j + 1), t ∈ L.drop i ++ R.drop j := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact List.mem_append_left _ (memDropSucc ht)
    · exact List.mem_append_right _ (memDropSucc ht)
  have total : sparse read n (L.take (i + 1)) + sign s (sparse read n (R.take (j + 1))) =
      sparse read n res + MvPolynomial.monomial (power n L[i].1) (read c) := by
    rw [inv.2.2.2, takeSucc hi, takeSucc hj, sign_add, vc, ← same]
    cases s <;> simp [sign, map_add, map_neg] <;> abel
  split
  · rename_i zero
    refine skipStep inv shrink ?_
    rw [total, zero]
    simp
  · rename_i nonzero
    refine pushStep (L[i].1, c) inv ⟨hu.1, hc, nonzero⟩
      (fun r hr => inv.2.2.1 r hr L[i] (List.mem_append_left _ (headMem hi))) ?_ shrink total.symm
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact headAbove hL.2 hi t ht
    · rw [same]; exact headAbove hR.2 hj t ht

private theorem vecClone32 (v : alloc.vec.Vec U32) :
    alloc.vec.CloneVec.clone core.clone.CloneU32 v ⦃ z => z = v ⦄ := by
  unfold alloc.vec.CloneVec.clone
  apply WP.spec_bind (Slice.clone_spec (by intros; rfl))
  rintro s rfl
  simp

theorem monomialClone (m : M) : monomial.Monomial.Insts.CoreCloneClone.clone m = ok m := by
  rcases m with ⟨⟨live, e⟩ | v⟩
  · have h := core.array.CloneArray.clone_spec core.clone.CloneU32 e (by intros; rfl)
    cases he : core.array.CloneArray.clone core.clone.CloneU32 e <;> simp [he, WP.spec_ok] at h
    subst h
    simp [monomial.Monomial.Insts.CoreCloneClone.clone, monomial.Exponents.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneU8.clone, lift, he]
  · have h := vecClone32 v
    cases he : alloc.vec.CloneVec.clone core.clone.CloneU32 v <;> simp [he, WP.spec_ok] at h
    subst h
    simp [monomial.Monomial.Insts.CoreCloneClone.clone, monomial.Exponents.Insts.CoreCloneClone.clone, he]

theorem termClone (t : M × Z) :
    core.clone.CloneTuple2.clone monomial.Monomial.Insts.CoreCloneClone
      cedar_arithmetic.integer.Integer.Insts.CoreCloneClone t = ok t := by
  rcases t with ⟨m, c⟩
  simp [core.clone.CloneTuple2.clone, monomialClone, integer_clone]

theorem sliceGet {α : Type} (s : Aeneas.Std.Slice α) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  simp [Slice.index_usize, Slice.getElem?_Usize_eq, h]

private theorem bindOk {α β : Type} {x : Result α} {k : α → Result β} {y : β}
    (h : Aeneas.Std.bind x k = ok y) : ∃ a, x = ok a ∧ k a = ok y := by
  cases x <;> simp_all

private theorem pushOk {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) :
    w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp only [ok.injEq] at h
    subst h
    simp [alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val]
  · simp at h

private theorem okOfSpec {α : Type} {x : Result α} {p : α → Prop} (s : x ⦃ p ⦄) {y : α}
    (h : x = ok y) : p y := by
  rw [h] at s
  simpa [WP.spec_ok] using s

private theorem succOk {i j : Usize} (h : (i + 1#usize : Result Usize) = ok j) : j.val = i.val + 1 := by
  have e := UScalar.add_equiv i 1#usize
  rw [h] at e
  simpa using e.2.1

/-- Partial correctness of the integer sum and difference. -/
def zSumPartial : Prop :=
  ∀ x y z, valid x → valid y → cedar_arithmetic.integer.arithmetic.Integer.add x y = ok z →
    valid z ∧ value z = value x + value y

def zDifferencePartial : Prop :=
  ∀ x y z, valid x → valid y → cedar_arithmetic.integer.arithmetic.Integer.subtract x y = ok z →
    valid z ∧ value z = value x - value y

/-- What the comparison of the two heads tells the merge. -/
def headFacts {C : Type} (n : Nat) (o : Order) (L R : List (M × C)) (i j : Nat) : Ordering → Prop
  | .lt => ∃ hj : j < R.length, ∀ hi : i < L.length, lt o (power n L[i].1) (power n R[j].1)
  | .eq => ∃ hi : i < L.length, ∃ hj : j < R.length, power n L[i].1 = power n R[j].1
  | .gt => ∃ hi : i < L.length, ∀ hj : j < R.length, lt o (power n R[j].1) (power n L[i].1)

theorem mergeLoop {s : Bool} (sum : s = false → zSumPartial) (diff : s = true → zDifferencePartial)
    (L R : Aeneas.Std.Slice (M × Z))
    (hL : canonical value valid n o L.val) (hR : canonical value valid n o R.val)
    (res : alloc.vec.Vec (M × Z)) (i j : Usize) (hi : i.val ≤ L.val.length) (hj : j.val ≤ R.val.length)
    (inv : MergeInv value valid n o s L.val R.val res.val i.val j.val) (out : alloc.vec.Vec (M × Z))
    (h : integer.core.merge_loop L R s o res i j = ok out) :
    canonical value valid n o out.val ∧
      sparse value n out.val = sparse value n L.val + sign s (sparse value n R.val) := by
  unfold integer.core.merge_loop at h
  rw [loop] at h
  simp only [integer.core.merge_loop.body] at h
  by_cases li : i < Slice.len L
  · have li' : i.val < L.val.length := by scalar_tac
    have ne : i ≠ Slice.len L := by scalar_tac
    simp only [li, ne, ite_true, ite_false, Std.bind_assoc, bind_ok] at h
    obtain ⟨cmp, hcmp, h⟩ := bindOk h
    have facts : headFacts n o L.val R.val i.val j.val cmp := by
      by_cases jR : j = Slice.len R
      · simp only [jR, ite_true, ok.injEq] at hcmp
        subst hcmp
        exact ⟨li', fun hj' => by scalar_tac⟩
      · have lj : j.val < R.val.length := by scalar_tac
        simp only [jR, ite_false, sliceGet L i li', sliceGet R j lj, bind_ok, uncurry] at hcmp
        have c := monomialCompare n o _ _ (hL.1 _ (List.getElem_mem li')).1
          (hR.1 _ (List.getElem_mem lj)).1 cmp hcmp
        cases cmp
        · exact ⟨lj, fun _ => c⟩
        · exact ⟨li', lj, c⟩
        · exact ⟨li', fun _ => c⟩
    cases cmp with
    | lt =>
      obtain ⟨lj, big⟩ := facts
      simp only [sliceGet R j lj, uncurry, bind_ok, Std.bind_assoc, monomialClone] at h
      obtain ⟨c, hc, h⟩ := bindOk h
      have cf : valid c ∧ value c = if s then -value R.val[j.val].2 else value R.val[j.val].2 := by
        have v := (hR.1 _ (List.getElem_mem lj)).2.1
        cases s
        · simp only [Bool.false_eq_true, ite_false, bind_ok, integer_clone, ok.injEq] at hc
          subst hc; exact ⟨v, rfl⟩
        · simp only [ite_true, bind_ok] at hc
          have e := okOfSpec (negate_spec _ v) hc
          exact ⟨e.1, by simpa using e.2⟩
      obtain ⟨res1, hp, h⟩ := bindOk h
      obtain ⟨j1, hj1, h⟩ := bindOk h
      have next := rightStep hL hR inv lj big c cf.1 cf.2
      rw [← pushOk hp] at next
      rw [← succOk hj1] at next
      have e1 := succOk hj1
      exact mergeLoop sum diff L R hL hR res1 i j1 hi (by rw [succOk hj1]; omega) next out (by
        unfold integer.core.merge_loop
        simpa only [integer.core.merge_loop.body, Std.bind_assoc, bind_ok, uncurry, monomialClone, termClone] using h)
    | eq =>
      obtain ⟨li2, lj, same⟩ := facts
      simp only [sliceGet L i li', sliceGet R j lj, uncurry, bind_ok, Std.bind_assoc, monomialClone] at h
      obtain ⟨c, hc, h⟩ := bindOk h
      have vl := (hL.1 _ (List.getElem_mem li')).2.1
      have vr := (hR.1 _ (List.getElem_mem lj)).2.1
      have cf : valid c ∧ value c = value L.val[i.val].2 +
          if s then -value R.val[j.val].2 else value R.val[j.val].2 := by
        cases s
        · simp only [Bool.false_eq_true, ite_false] at hc
          have e := sum rfl _ _ c vl vr hc
          exact ⟨e.1, by simpa using e.2⟩
        · simp only [ite_true] at hc
          have e := diff rfl _ _ c vl vr hc
          exact ⟨e.1, by simp [e.2, sub_eq_add_neg]⟩
      obtain ⟨b, hb, h⟩ := bindOk h
      obtain ⟨res1, hr1, h⟩ := bindOk h
      obtain ⟨i1, hi1, h⟩ := bindOk h
      obtain ⟨j1, hj1, h⟩ := bindOk h
      have next := equalStep hL hR inv li2 lj same c cf.1 cf.2
      have eres : res1.val = if value c = 0 then res.val else res.val ++ [(L.val[i.val].1, c)] := by
        rw [zero_eq c cf.1, ok.injEq] at hb
        subst hb
        by_cases z : value c = 0
        · simp only [z, decide_true, ite_true, ok.injEq] at hr1 ⊢
          rw [hr1]
        · simp only [z, decide_false, Bool.false_eq_true, ite_false] at hr1 ⊢
          exact pushOk hr1
      rw [← eres] at next
      rw [← succOk hi1, ← succOk hj1] at next
      have e1 := succOk hi1
      have e2 := succOk hj1
      exact mergeLoop sum diff L R hL hR res1 i1 j1 (by rw [succOk hi1]; omega)
        (by rw [succOk hj1]; omega) next out (by
        unfold integer.core.merge_loop
        simpa only [integer.core.merge_loop.body, Std.bind_assoc, bind_ok, uncurry, monomialClone, termClone] using h)
    | gt =>
      obtain ⟨li2, big⟩ := facts
      simp only [sliceGet L i li', bind_ok, Std.bind_assoc, termClone] at h
      obtain ⟨res1, hp, h⟩ := bindOk h
      obtain ⟨i1, hi1, h⟩ := bindOk h
      have next := leftStep hL hR inv li2 big
      rw [← pushOk hp] at next
      rw [← succOk hi1] at next
      have e1 := succOk hi1
      exact mergeLoop sum diff L R hL hR res1 i1 j (by rw [succOk hi1]; omega) hj next out (by
        unfold integer.core.merge_loop
        simpa only [integer.core.merge_loop.body, Std.bind_assoc, bind_ok, uncurry, monomialClone, termClone] using h)
  · have ieq : i.val = L.val.length := by scalar_tac
    simp only [li, ite_false] at h
    by_cases lj0 : j < Slice.len R
    · have lj' : j.val < R.val.length := by scalar_tac
      have isL : i = Slice.len L := by scalar_tac
      simp only [lj0, ite_true, Std.bind_assoc, bind_ok] at h
      obtain ⟨cmp, hcmp, h⟩ := bindOk h
      simp only [isL, ite_true, ok.injEq] at hcmp
      subst hcmp
      have facts : headFacts n o L.val R.val i.val j.val .lt :=
        ⟨lj', fun hi' => absurd hi' (by omega)⟩
      obtain ⟨lj, big⟩ := facts
      simp only [sliceGet R j lj, uncurry, bind_ok, Std.bind_assoc, monomialClone] at h
      obtain ⟨c, hc, h⟩ := bindOk h
      have cf : valid c ∧ value c = if s then -value R.val[j.val].2 else value R.val[j.val].2 := by
        have v := (hR.1 _ (List.getElem_mem lj)).2.1
        cases s
        · simp only [Bool.false_eq_true, ite_false, bind_ok, integer_clone, ok.injEq] at hc
          subst hc; exact ⟨v, rfl⟩
        · simp only [ite_true, bind_ok] at hc
          have e := okOfSpec (negate_spec _ v) hc
          exact ⟨e.1, by simpa using e.2⟩
      obtain ⟨res1, hp, h⟩ := bindOk h
      obtain ⟨j1, hj1, h⟩ := bindOk h
      have next := rightStep hL hR inv lj big c cf.1 cf.2
      rw [← pushOk hp] at next
      rw [← succOk hj1] at next
      have e1 := succOk hj1
      exact mergeLoop sum diff L R hL hR res1 i j1 hi (by rw [succOk hj1]; omega) next out (by
        unfold integer.core.merge_loop
        simpa only [integer.core.merge_loop.body, Std.bind_assoc, bind_ok, uncurry, monomialClone, termClone] using h)
    · have jeq : j.val = R.val.length := by scalar_tac
      simp only [lj0, ite_false, bind_ok, ok.injEq] at h
      subst h
      obtain ⟨A, B, _, D⟩ := inv
      rw [ieq, jeq, List.take_length, List.take_length] at D
      exact ⟨⟨A, B⟩, D⟩
termination_by (L.val.length - i.val) + (R.val.length - j.val)
decreasing_by all_goals omega

theorem mergeTop {s : Bool} (sum : s = false → zSumPartial) (diff : s = true → zDifferencePartial)
    (L R : Aeneas.Std.Slice (M × Z))
    (hL : canonical value valid n o L.val) (hR : canonical value valid n o R.val)
    (out : alloc.vec.Vec (M × Z)) (h : integer.core.merge L R s o = ok out) :
    canonical value valid n o out.val ∧
      sparse value n out.val = sparse value n L.val + sign s (sparse value n R.val) := by
  unfold integer.core.merge at h
  obtain ⟨k, _, h⟩ := bindOk h
  refine mergeLoop sum diff L R hL hR _ 0#usize 0#usize (by simp) (by simp) ?_ out h
  refine ⟨by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity], by
    simp [alloc.vec.Vec.with_capacity], ?_⟩
  cases s <;> simp [alloc.vec.Vec.with_capacity, sparse, sign]

/-- Integer addition meets its contract, given partial correctness of the
integer sum of two coefficients. -/
theorem zAddOfSum (n : Nat) (o : Order) (a b : ZS) (sum : zSumPartial) : zAddSpec n o a b := by
  intro ha hb out h
  unfold integer.core.MultivariateIntegerPolynomial.add at h
  obtain ⟨r, _, h⟩ := bindOk h
  cases r with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Std.bind_assoc] at h
    obtain ⟨v, hv, h⟩ := bindOk h
    simp only [integer.core.MultivariateIntegerPolynomial.with_terms, bind_ok] at h
    have e := core.result.Result.Ok.inj (Result.ok_injective h)
    subst e
    rw [ha.2.1] at hv
    have m := mergeTop (fun _ => sum) (fun e => by cases e) _ _
      (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using ha.2.2.1)
      (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using hb.2.2.1) v hv
    refine ⟨ha.1, ha.2.1, m.1, ?_⟩
    simp only [zValue] at m ⊢
    simpa [sign, alloc.vec.Vec.deref, alloc.vec.Vec.val] using m.2

/-- Integer subtraction meets its contract, given partial correctness of the
integer difference of two coefficients (and of negation, which is proved). -/
theorem zSubtractOfDifference (n : Nat) (o : Order) (a b : ZS) (diff : zDifferencePartial) :
    zSubtractSpec n o a b := by
  intro ha hb out h
  unfold integer.core.MultivariateIntegerPolynomial.subtract at h
  obtain ⟨r, _, h⟩ := bindOk h
  cases r with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Std.bind_assoc] at h
    obtain ⟨v, hv, h⟩ := bindOk h
    simp only [integer.core.MultivariateIntegerPolynomial.with_terms, bind_ok] at h
    have e := core.result.Result.Ok.inj (Result.ok_injective h)
    subst e
    rw [ha.2.1] at hv
    have m := mergeTop (fun e => by cases e) (fun _ => diff) _ _
      (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using ha.2.2.1)
      (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using hb.2.2.1) v hv
    refine ⟨ha.1, ha.2.1, m.1, ?_⟩
    simp only [zValue] at m ⊢
    simpa [sign, sub_eq_add_neg, alloc.vec.Vec.deref, alloc.vec.Vec.val] using m.2

theorem qTermClone (t : M × Q) :
    core.clone.CloneTuple2.clone monomial.Monomial.Insts.CoreCloneClone
      cedar_arithmetic.rational.Rational.Insts.CoreCloneClone t = ok t := by
  rcases t with ⟨m, c⟩
  simp [core.clone.CloneTuple2.clone, monomialClone, qclone]

/-- Partial correctness of the rational sum and difference. -/
def qSumPartial (run : Exec) : Prop :=
  ∀ x y z, Normal x → Normal y → cedar_arithmetic.rational.Rational.add x y run = ok (.Ok z) →
    Normal z ∧ ratValue z = ratValue x + ratValue y

def qDifferencePartial (run : Exec) : Prop :=
  ∀ x y z, Normal x → Normal y → cedar_arithmetic.rational.Rational.subtract x y run = ok (.Ok z) →
    Normal z ∧ ratValue z = ratValue x - ratValue y

theorem qMergeLoop {s : Bool} (run : Exec) (sum : s = false → qSumPartial run)
    (diff : s = true → qDifferencePartial run)
    (L R : Aeneas.Std.Slice (M × Q))
    (hL : canonical ratValue Normal n o L.val) (hR : canonical ratValue Normal n o R.val)
    (res : alloc.vec.Vec (M × Q)) (i j : Usize) (hi : i.val ≤ L.val.length) (hj : j.val ≤ R.val.length)
    (inv : MergeInv ratValue Normal n o s L.val R.val res.val i.val j.val) (out : alloc.vec.Vec (M × Q))
    (h : rational.core.merge_loop L R s o run res i j = ok (.Ok out)) :
    canonical ratValue Normal n o out.val ∧
      sparse ratValue n out.val = sparse ratValue n L.val + sign s (sparse ratValue n R.val) := by
  unfold rational.core.merge_loop at h
  rw [loop] at h
  simp only [rational.core.merge_loop.body] at h
  by_cases li : i < Slice.len L
  · have li' : i.val < L.val.length := by scalar_tac
    have ne : i ≠ Slice.len L := by scalar_tac
    simp only [li, ne, ite_true, ite_false, Std.bind_assoc, bind_ok] at h
    obtain ⟨cmp, hcmp, h⟩ := bindOk h
    have facts : headFacts n o L.val R.val i.val j.val cmp := by
      by_cases jR : j = Slice.len R
      · simp only [jR, ite_true, ok.injEq] at hcmp
        subst hcmp
        exact ⟨li', fun hj' => by scalar_tac⟩
      · have lj : j.val < R.val.length := by scalar_tac
        simp only [jR, ite_false, sliceGet L i li', sliceGet R j lj, bind_ok, uncurry] at hcmp
        have c := monomialCompare n o _ _ (hL.1 _ (List.getElem_mem li')).1
          (hR.1 _ (List.getElem_mem lj)).1 cmp hcmp
        cases cmp
        · exact ⟨lj, fun _ => c⟩
        · exact ⟨li', lj, c⟩
        · exact ⟨li', fun _ => c⟩
    cases cmp with
    | lt =>
      obtain ⟨lj, big⟩ := facts
      simp only [sliceGet R j lj, uncurry, bind_ok, Std.bind_assoc, monomialClone] at h
      obtain ⟨c, hc, h⟩ := bindOk h
      have cf : Normal c ∧ ratValue c = if s then -ratValue R.val[j.val].2 else ratValue R.val[j.val].2 := by
        have v := (hR.1 _ (List.getElem_mem lj)).2.1
        cases s
        · simp only [Bool.false_eq_true, ite_false, bind_ok, qclone, ok.injEq] at hc
          subst hc; exact ⟨v, rfl⟩
        · simp only [ite_true, bind_ok] at hc
          have e := okOfSpec (rational_negate_spec _ v) hc
          exact ⟨e.1.1, by simpa using e.1.2⟩
      obtain ⟨res1, hp, h⟩ := bindOk h
      obtain ⟨j1, hj1, h⟩ := bindOk h
      have next := rightStep hL hR inv lj big c cf.1 cf.2
      rw [← pushOk hp] at next
      rw [← succOk hj1] at next
      have e1 := succOk hj1
      exact qMergeLoop run sum diff L R hL hR res1 i j1 hi (by rw [succOk hj1]; omega) next out (by
        unfold rational.core.merge_loop
        simpa only [rational.core.merge_loop.body, Std.bind_assoc, bind_ok, uncurry, monomialClone, qTermClone,
          core.result.Result.Insts.CoreOpsTry.branch] using h)
    | eq =>
      obtain ⟨li2, lj, same⟩ := facts
      simp only [sliceGet L i li', sliceGet R j lj, uncurry, bind_ok, Std.bind_assoc] at h
      obtain ⟨r2, hr2, h⟩ := bindOk h
      cases r2 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok c =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Std.bind_assoc] at h
        have vl := (hL.1 _ (List.getElem_mem li')).2.1
        have vr := (hR.1 _ (List.getElem_mem lj)).2.1
        have cf : Normal c ∧ ratValue c = ratValue L.val[i.val].2 +
            if s then -ratValue R.val[j.val].2 else ratValue R.val[j.val].2 := by
          cases s
          · simp only [rational.core.combine, Bool.false_eq_true, ite_false] at hr2
            have e := sum rfl _ _ c vl vr hr2
            exact ⟨e.1, by simpa using e.2⟩
          · simp only [rational.core.combine, ite_true] at hr2
            have e := diff rfl _ _ c vl vr hr2
            exact ⟨e.1, by simp [e.2, sub_eq_add_neg]⟩
        obtain ⟨res1, hr1, h⟩ := bindOk h
        obtain ⟨i1, hi1, h⟩ := bindOk h
        obtain ⟨j1, hj1, h⟩ := bindOk h
        have next := equalStep hL hR inv li2 lj same c cf.1 cf.2
        have eres : res1.val = if ratValue c = 0 then res.val else res.val ++ [(L.val[i.val].1, c)] := by
          unfold rational.core.push_nonzero at hr1
          rw [qzero c cf.1, bind_ok] at hr1
          by_cases z : ratValue c = 0
          · simp only [z, decide_true, ite_true, ok.injEq] at hr1 ⊢
            rw [hr1]
          · simp only [z, decide_false, Bool.false_eq_true, ite_false, monomialClone, bind_ok] at hr1 ⊢
            exact pushOk hr1
        rw [← eres] at next
        rw [← succOk hi1, ← succOk hj1] at next
        have e1 := succOk hi1
        have e2 := succOk hj1
        exact qMergeLoop run sum diff L R hL hR res1 i1 j1 (by rw [succOk hi1]; omega)
          (by rw [succOk hj1]; omega) next out (by
          unfold rational.core.merge_loop
          simpa only [rational.core.merge_loop.body, Std.bind_assoc, bind_ok, uncurry, monomialClone, qTermClone,
          core.result.Result.Insts.CoreOpsTry.branch] using h)
    | gt =>
      obtain ⟨li2, big⟩ := facts
      simp only [sliceGet L i li', bind_ok, Std.bind_assoc, qTermClone] at h
      obtain ⟨res1, hp, h⟩ := bindOk h
      obtain ⟨i1, hi1, h⟩ := bindOk h
      have next := leftStep hL hR inv li2 big
      rw [← pushOk hp] at next
      rw [← succOk hi1] at next
      have e1 := succOk hi1
      exact qMergeLoop run sum diff L R hL hR res1 i1 j (by rw [succOk hi1]; omega) hj next out (by
        unfold rational.core.merge_loop
        simpa only [rational.core.merge_loop.body, Std.bind_assoc, bind_ok, uncurry, monomialClone, qTermClone,
          core.result.Result.Insts.CoreOpsTry.branch] using h)
  · have ieq : i.val = L.val.length := by scalar_tac
    simp only [li, ite_false] at h
    by_cases lj0 : j < Slice.len R
    · have lj' : j.val < R.val.length := by scalar_tac
      have isL : i = Slice.len L := by scalar_tac
      simp only [lj0, ite_true, Std.bind_assoc, bind_ok] at h
      obtain ⟨cmp, hcmp, h⟩ := bindOk h
      simp only [isL, ite_true, ok.injEq] at hcmp
      subst hcmp
      have facts : headFacts n o L.val R.val i.val j.val .lt :=
        ⟨lj', fun hi' => absurd hi' (by omega)⟩
      obtain ⟨lj, big⟩ := facts
      simp only [sliceGet R j lj, uncurry, bind_ok, Std.bind_assoc, monomialClone] at h
      obtain ⟨c, hc, h⟩ := bindOk h
      have cf : Normal c ∧ ratValue c = if s then -ratValue R.val[j.val].2 else ratValue R.val[j.val].2 := by
        have v := (hR.1 _ (List.getElem_mem lj)).2.1
        cases s
        · simp only [Bool.false_eq_true, ite_false, bind_ok, qclone, ok.injEq] at hc
          subst hc; exact ⟨v, rfl⟩
        · simp only [ite_true, bind_ok] at hc
          have e := okOfSpec (rational_negate_spec _ v) hc
          exact ⟨e.1.1, by simpa using e.1.2⟩
      obtain ⟨res1, hp, h⟩ := bindOk h
      obtain ⟨j1, hj1, h⟩ := bindOk h
      have next := rightStep hL hR inv lj big c cf.1 cf.2
      rw [← pushOk hp] at next
      rw [← succOk hj1] at next
      have e1 := succOk hj1
      exact qMergeLoop run sum diff L R hL hR res1 i j1 hi (by rw [succOk hj1]; omega) next out (by
        unfold rational.core.merge_loop
        simpa only [rational.core.merge_loop.body, Std.bind_assoc, bind_ok, uncurry, monomialClone, qTermClone,
          core.result.Result.Insts.CoreOpsTry.branch] using h)
    · have jeq : j.val = R.val.length := by scalar_tac
      simp only [lj0, ite_false, bind_ok, ok.injEq, core.result.Result.Ok.injEq] at h
      subst h
      obtain ⟨A, B, _, D⟩ := inv
      rw [ieq, jeq, List.take_length, List.take_length] at D
      exact ⟨⟨A, B⟩, D⟩
termination_by (L.val.length - i.val) + (R.val.length - j.val)
decreasing_by all_goals omega


/-- Integer schoolbook multiplication meets its contract, given only partial
correctness of the coefficient sum and product. -/
theorem zMultiplyOfSumProduct (n : Nat) (o : Order) (a b : ZS) (run : Exec)
    (sum : zSumPartial) (prod : zProductPartial run) : zMultiplySpec n o a b run :=
  zMultiplyOfAddProduct a b run (fun x y => zAddOfSum n o x y sum) prod

theorem qMergeTop {s : Bool} (run : Exec) (sum : s = false → qSumPartial run)
    (diff : s = true → qDifferencePartial run) (L R : Aeneas.Std.Slice (M × Q))
    (hL : canonical ratValue Normal n o L.val) (hR : canonical ratValue Normal n o R.val)
    (out : alloc.vec.Vec (M × Q)) (h : rational.core.merge L R s o run = ok (.Ok out)) :
    canonical ratValue Normal n o out.val ∧
      sparse ratValue n out.val = sparse ratValue n L.val + sign s (sparse ratValue n R.val) := by
  unfold rational.core.merge at h
  obtain ⟨k, _, h⟩ := bindOk h
  refine qMergeLoop run sum diff L R hL hR _ 0#usize 0#usize (by simp) (by simp) ?_ out h
  refine ⟨by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity], by
    simp [alloc.vec.Vec.with_capacity], ?_⟩
  cases s <;> simp [alloc.vec.Vec.with_capacity, sparse, sign]

private theorem qCombine {s : Bool} (run : Exec) (sum : s = false → qSumPartial run)
    (diff : s = true → qDifferencePartial run) (n : Nat) (o : Order) (a b : QS)
    (ha : qRep n o (qValue n a) a) (hb : qRep n o (qValue n b) b) (out : QS)
    (h : (do
      let r ← rational.core.MultivariateRationalPolynomial.check_ring a b
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let r1 ← rational.core.merge (alloc.vec.Vec.deref a.terms) (alloc.vec.Vec.deref b.terms) s a.order run
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let mrp ← rational.core.MultivariateRationalPolynomial.with_terms a val
          ok (core.result.Result.Ok mrp)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            rational.MultivariateRationalPolynomial
            cedar_polynomials.error.PolynomialError.Insts.CoreConvertFromInterrupt residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          rational.MultivariateRationalPolynomial
          (core.convert.FromSame cedar_polynomials.error.PolynomialError) residual) = ok (.Ok out)) :
    qRep n o (qValue n a + sign s (qValue n b)) out := by
  obtain ⟨r, _, h⟩ := bindOk h
  cases r with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Std.bind_assoc] at h
    obtain ⟨r1, hv, h⟩ := bindOk h
    cases r1 with
    | Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        cedar_polynomials.error.PolynomialError.Insts.CoreConvertFromInterrupt.from] at h
    | Ok v =>
      simp only [rational.core.MultivariateRationalPolynomial.with_terms, bind_ok] at h
      have e := core.result.Result.Ok.inj (Result.ok_injective h)
      subst e
      rw [ha.2.1] at hv
      have m := qMergeTop run sum diff _ _
        (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using ha.2.2.1)
        (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using hb.2.2.1) v hv
      refine ⟨ha.1, ha.2.1, m.1, ?_⟩
      simp only [qValue] at m ⊢
      simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using m.2

/-- Rational addition meets its contract, given partial correctness of the
rational sum of two coefficients. -/
theorem qAddOfSum (n : Nat) (o : Order) (a b : QS) (run : Exec) (sum : qSumPartial run) :
    qAddSpec n o a b run := by
  intro ha hb out h
  have r := qCombine run (s := false) (fun _ => sum) (fun e => by cases e) n o a b ha hb out h
  simpa [sign] using r

/-- Rational subtraction meets its contract, given partial correctness of the
rational difference of two coefficients. -/
theorem qSubtractOfDifference (n : Nat) (o : Order) (a b : QS) (run : Exec)
    (diff : qDifferencePartial run) : qSubtractSpec n o a b run := by
  intro ha hb out h
  have r := qCombine run (s := true) (fun e => by cases e) (fun _ => diff) n o a b ha hb out h
  simpa [sign, sub_eq_add_neg] using r

/-- Rational schoolbook multiplication meets its contract, given only partial
correctness of the coefficient sum and product. -/
theorem qMultiplyOfSumProduct (n : Nat) (o : Order) (a b : QS) (run : Exec)
    (sum : qSumPartial run) (prod : qProductPartial run) : qMultiplySpec n o a b run :=
  qMultiplyOfAddProduct a b run (fun x y => qAddOfSum n o x y run sum) prod

end Cedar.Verified.Poly.Multivariate
