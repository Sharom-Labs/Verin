module

public import Cedar.Verified.Poly.Scale

/-! Sparse addition and subtraction merge two canonical term lists. The
    invariant: the output so far is canonical, every output term is above
    every term not yet read, and its value is the sum (or difference) of the
    prefixes read. -/
public section
namespace Cedar.Verified.Poly.Multivariate
open Aeneas Std Result ControlFlow cedar_polynomials.multivariate

variable {n : Nat} {o : Order}

/-- Descending order between consecutive canonical terms. -/
abbrev above (n : Nat) (o : Order) (a b : M × Z) : Prop := lt o (power n b.1) (power n a.1)

noncomputable def sign (subtract : Bool) (x : Polynomial n ℤ) : Polynomial n ℤ := if subtract then -x else x

theorem sign_add (s : Bool) (x y : Polynomial n ℤ) : sign s (x + y) = sign s x + sign s y := by
  cases s <;> simp [sign, add_comm]

def MergeInv (n : Nat) (o : Order) (s : Bool) (L R res : List (M × Z)) (i j : Nat) : Prop :=
  (∀ t ∈ res, validMonomial n t.1 ∧ valid t.2 ∧ value t.2 ≠ 0) ∧
  res.Pairwise (above n o) ∧
  (∀ r ∈ res, ∀ t ∈ L.drop i ++ R.drop j, lt o (power n t.1) (power n r.1)) ∧
  sparse value n res = sparse value n (L.take i) + sign s (sparse value n (R.take j))

theorem headAbove {L : List (M × Z)} (hs : L.Pairwise (above n o)) {i : Nat} (hi : i < L.length) :
    ∀ t ∈ L.drop (i + 1), lt o (power n t.1) (power n L[i].1) := by
  have h := hs.sublist (List.drop_sublist i L)
  rw [List.drop_eq_getElem_cons hi] at h
  exact (List.pairwise_cons.mp h).1

theorem memDropSucc {L : List (M × Z)} {i : Nat} {t : M × Z} (h : t ∈ L.drop (i + 1)) :
    t ∈ L.drop i := by
  rcases Nat.lt_or_ge i L.length with hi | hi
  · rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_of_mem _ h
  · simp [List.drop_eq_nil_of_le (Nat.le_succ_of_le hi)] at h

theorem takeSucc {L : List (M × Z)} {i : Nat} (hi : i < L.length) :
    sparse value n (L.take (i + 1)) = sparse value n (L.take i) + MvPolynomial.monomial (power n L[i].1) (value L[i].2) := by
  rw [List.take_add_one, sparse_append, List.getElem?_eq_getElem hi]
  simp [sparse]

/-- Push a term `u` that is above everything still unread; the caller
    supplies the new value identity. -/
theorem pushStep {s : Bool} {L R res : List (M × Z)} {i j i' j' : Nat} (u : M × Z)
    (inv : MergeInv n o s L R res i j)
    (hu : validMonomial n u.1 ∧ valid u.2 ∧ value u.2 ≠ 0)
    (below : ∀ r ∈ res, lt o (power n u.1) (power n r.1))
    (rest : ∀ t ∈ L.drop i' ++ R.drop j', lt o (power n t.1) (power n u.1))
    (shrink : ∀ t ∈ L.drop i' ++ R.drop j', t ∈ L.drop i ++ R.drop j)
    (sum : sparse value n res + MvPolynomial.monomial (power n u.1) (value u.2) =
      sparse value n (L.take i') + sign s (sparse value n (R.take j'))) :
    MergeInv n o s L R (res ++ [u]) i' j' := by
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

theorem skipStep {s : Bool} {L R res : List (M × Z)} {i j i' j' : Nat}
    (inv : MergeInv n o s L R res i j)
    (shrink : ∀ t ∈ L.drop i' ++ R.drop j', t ∈ L.drop i ++ R.drop j)
    (sum : sparse value n res = sparse value n (L.take i') + sign s (sparse value n (R.take j'))) :
    MergeInv n o s L R res i' j' :=
  ⟨inv.1, inv.2.1, fun r hr t ht => inv.2.2.1 r hr t (shrink t ht), sum⟩

theorem headMem {L : List (M × Z)} {i : Nat} (hi : i < L.length) : L[i] ∈ L.drop i := by
  rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_self

theorem dropCases {L : List (M × Z)} {i : Nat} {t : M × Z} (h : t ∈ L.drop i) :
    ∃ hi : i < L.length, t = L[i] ∨ t ∈ L.drop (i + 1) := by
  rcases Nat.lt_or_ge i L.length with hi | hi
  · rw [List.drop_eq_getElem_cons hi] at h
    exact ⟨hi, List.mem_cons.mp h⟩
  · simp [List.drop_eq_nil_of_le hi] at h

/-- The left head is the larger: copy it. -/
theorem leftStep {s : Bool} {L R res : List (M × Z)} {i j : Nat}
    (hL : canonical value valid n o L) (hR : canonical value valid n o R)
    (inv : MergeInv n o s L R res i j) (hi : i < L.length)
    (bigger : ∀ hj : j < R.length, lt o (power n R[j].1) (power n L[i].1)) :
    MergeInv n o s L R (res ++ [L[i]]) (i + 1) j := by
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
theorem rightStep {s : Bool} {L R res : List (M × Z)} {i j : Nat}
    (hL : canonical value valid n o L) (hR : canonical value valid n o R)
    (inv : MergeInv n o s L R res i j) (hj : j < R.length)
    (bigger : ∀ hi : i < L.length, lt o (power n L[i].1) (power n R[j].1))
    (c : Z) (hc : valid c) (vc : value c = if s then -value R[j].2 else value R[j].2) :
    MergeInv n o s L R (res ++ [(R[j].1, c)]) i (j + 1) := by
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
theorem equalStep {s : Bool} {L R res : List (M × Z)} {i j : Nat}
    (hL : canonical value valid n o L) (hR : canonical value valid n o R)
    (inv : MergeInv n o s L R res i j) (hi : i < L.length) (hj : j < R.length)
    (same : power n L[i].1 = power n R[j].1)
    (c : Z) (hc : valid c) (vc : value c = value L[i].2 + if s then -value R[j].2 else value R[j].2) :
    MergeInv n o s L R (if value c = 0 then res else res ++ [(L[i].1, c)]) (i + 1) (j + 1) := by
  have hu := hL.1 _ (List.getElem_mem hi)
  have shrink : ∀ t ∈ L.drop (i + 1) ++ R.drop (j + 1), t ∈ L.drop i ++ R.drop j := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact List.mem_append_left _ (memDropSucc ht)
    · exact List.mem_append_right _ (memDropSucc ht)
  have total : sparse value n (L.take (i + 1)) + sign s (sparse value n (R.take (j + 1))) =
      sparse value n res + MvPolynomial.monomial (power n L[i].1) (value c) := by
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

end Cedar.Verified.Poly.Multivariate
