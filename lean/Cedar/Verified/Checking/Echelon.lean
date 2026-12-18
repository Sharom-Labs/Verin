module
public import Cedar.Verified.Checking.Pivot

/-! The invariant after processing the first `k` columns. Pivots lead
    their rows, form unit columns and increase strictly. -/
@[expose] public section
namespace Cedar.Verified.Checking.Dense
open Matrix
variable {m n : ℕ} {A : Mat m n} {p : List ℕ} {k : ℕ}

structure Form {K : Type} [Field K] (A : Matrix (Fin m) (Fin n) K) (p : List ℕ) (k : ℕ) : Prop where
  rows : p.length ≤ m
  cols : ∀ i, i < p.length → p[i]! < k
  inc : ∀ i j, i < j → j < p.length → p[i]! < p[j]!
  leading : ∀ (i : Fin m) (j : Fin n), i.val < p.length → j.val < p[i.val]! → A i j = 0
  unit : ∀ t, t < p.length → ∀ (i : Fin m) (j : Fin n), j.val = p[t]! →
    A i j = if i.val = t then 1 else 0
  tail : ∀ (i : Fin m) (j : Fin n), p.length ≤ i.val → j.val < k → A i j = 0

theorem start (A : Mat m n) : Form A [] 0 := by constructor <;> simp

theorem Form.skip (h : Form A p k) (z : ∀ (i : Fin m) (j : Fin n), p.length ≤ i.val →
    j.val = k → A i j = 0) : Form A p (k+1) := by
  refine ⟨h.rows,fun i hi => Nat.lt_succ_of_lt (h.cols i hi),h.inc,h.leading,h.unit,?_⟩
  intro i j hi hj
  exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim (h.tail i j hi) (z i j hi)

private theorem old (a : ℕ) {i : ℕ} (hi : i < p.length) :
    (p ++ [a])[i]! = p[i]! := by
  rw [getElem!_pos _ _ (by simp; omega),getElem!_pos p i hi,List.getElem_append_left hi]

private theorem last (a : ℕ) : (p ++ [a])[p.length]! = a := by
  rw [getElem!_pos _ _ (by simp),List.getElem_append_right (by omega)]; simp

theorem Form.step (h : Form A p k) (r f : Fin m) (c : Fin n)
    (hr : r.val = p.length) (hf : p.length ≤ f.val) (hc : c.val = k) (hn : A f c ≠ 0) :
    Form (pivot A r f c) (p ++ [k]) (k+1) := by
  have len : (p ++ [k]).length = p.length + 1 := by simp
  have before (i : Fin m) (j : Fin n) (hj : j.val < k) :
      pivot A r f c i j = A i j := by
    simp only [pivot,of_apply,h.tail f j hf hj,zero_mul,mul_zero,neg_zero,add_zero]
    split
    · subst i; exact (h.tail r j hr.ge hj).symm
    split
    · subst i; rw [h.tail r j hr.ge hj,h.tail f j hf hj]
    rfl
  have pc (i : Fin m) : pivot A r f c i c = if i.val = p.length then 1 else 0 := by
    simp [pivot,mul_inv_cancel₀ hn,← hr,Fin.ext_iff]
  constructor
  · omega
  · intro i hi
    by_cases e : i = p.length
    · subst i; rw [last]; omega
    have lt : i < p.length := by omega
    rw [old _ lt]; exact Nat.lt_succ_of_lt (h.cols i lt)
  · intro i j hij hj
    have lt : i < p.length := by omega
    rw [old _ lt]
    by_cases e : j = p.length
    · subst j; rw [last]; exact h.cols i lt
    rw [old _ (show j < p.length by omega)]; exact h.inc i j hij (by omega)
  · intro i j hi hj
    by_cases e : i.val = p.length
    · rw [e,last] at hj; rw [before i j hj,h.tail i j e.ge hj]
    have lt : i.val < p.length := by omega
    rw [old _ lt] at hj; rw [before i j (hj.trans (h.cols _ lt)),h.leading i j lt hj]
  · intro t ht i j hj
    by_cases e : t = p.length
    · subst t; rw [last] at hj; rw [show j = c by omega,pc]
    have lt : t < p.length := by omega
    rw [old _ lt] at hj
    rw [before i j (hj.trans_lt (h.cols _ lt)),h.unit t lt i j hj]
  · intro i j hi hj
    by_cases e : j = c
    · subst j; rw [pc,ite_eq_right (by omega)]
    rw [before i j (by omega),h.tail i j (by omega) (by omega)]

theorem Form.rank {K : Type} [Field K] {A : Matrix (Fin m) (Fin n) K} (h : Form A p n) : A.rank = p.length := by
  let r := Fin.castLE h.rows
  let c : Fin p.length → Fin n := fun i => ⟨p[i.val]!,h.cols _ i.isLt⟩
  have sub : A.submatrix r c = 1 := by
    ext i j
    simpa [Matrix.one_apply,r,Fin.ext_iff] using h.unit j.val j.isLt (r i) (c j) rfl
  apply le_antisymm
  · let s := Finset.univ.image r
    have card : s.card ≤ p.length := by simpa using Finset.card_image_le (f := r) (s := Finset.univ)
    refine (A.rank_le_card_of_support_subset s ?_).trans card
    rw [Function.support_subset_iff']
    intro i hi
    have bound : p.length ≤ i.val := by
      by_contra! lt
      exact hi (Finset.mem_image.mpr ⟨⟨i.val,lt⟩,Finset.mem_univ _,rfl⟩)
    funext j; exact h.tail i j bound j.isLt
  · have lower := A.rank_submatrix_le r c
    simpa [sub] using lower

theorem Form.full {B : Mat n n} (h : Form B p n) (e : p.length = n) : B = 1 := by
  let c : Fin n → Fin n := fun i => ⟨p[i.val]!,h.cols _ (by omega)⟩
  have mono : StrictMono c := fun i j hij => h.inc i.val j.val hij (by omega)
  ext i j
  have ej : j.val = p[j.val]! := congrArg Fin.val (congrFun mono.eq_id j).symm
  simpa [Matrix.one_apply,Fin.ext_iff] using h.unit j.val (by omega) i j ej
