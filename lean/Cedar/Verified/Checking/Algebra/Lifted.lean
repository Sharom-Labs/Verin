module
public import Cedar.Verified.Checking.Arithmetic
import Mathlib.Data.Multiset.Basic
import all Cedar.Extracted.Checking.Gaussian

/-! Soundness of structural substitution. The sorting oracle need not
    implement any particular order: insertion only permutes children. -/
@[expose] public section
open Aeneas Std Result WP cedar_checking.core.lifted
namespace Cedar.Verified.Checking.Lifted
open Returned

structure Interpretation (M : Type) where
  leaf : Usize → M
  ordered : Usize → List M → M
  commutative : Usize → Multiset M → M

variable {M : Type} (s : Interpretation M)

/-- The meaning of already substituted syntax. References are leaves here;
    `Source` describes the substitution semantics of the input syntax. -/
def values : LiftTree → List M
  | .Leaf i | .Reference _ i => [s.leaf i]
  | .Ordered tag children => [s.ordered tag (values children)]
  | .Commutative tag children => [s.commutative tag (values children)]
  | .Cons a b => values a ++ values b
  | .Nil => []

inductive Source (defs : List LiftTree) : Usize → LiftTree → List M → Prop where
  | leaf {i scope} : Source defs scope (.Leaf i) [s.leaf i]
  | unbound {scope i leaf} : (¬i < scope ∨ defs[i.val]? = none) →
      Source defs scope (.Reference i leaf) [s.leaf leaf]
  | bound {scope i leaf e v} : i < scope → defs[i.val]? = some e → Source defs i e v →
      Source defs scope (.Reference i leaf) v
  | ordered {scope tag children vs} : Source defs scope children vs →
      Source defs scope (.Ordered tag children) [s.ordered tag vs]
  | commutative {scope tag children vs} : Source defs scope children vs →
      Source defs scope (.Commutative tag children) [s.commutative tag vs]
  | cons {scope a b av bv} : Source defs scope a av → Source defs scope b bv →
      Source defs scope (.Cons a b) (av ++ bv)
  | nil {scope} : Source defs scope .Nil []

variable {A : Type} {ord : OrderTrees A} {a : A}

private theorem insert_values (x ys z : LiftTree) (h : insert ord a x ys = ok z) :
    (values s z).Perm (values s x ++ values s ys) := by
  induction ys generalizing z with
  | Cons y tail _ ih =>
    rw [insert.eq_def] at h
    obtain ⟨b, _, h⟩ := splitBind h
    cases b <;> simp at h
    · subst z; simp [values]
    · obtain ⟨t, ht, h⟩ := splitBind h
      simp at h; subst z
      refine ((ih _ ht).append_left _).trans ?_
      simpa only [values, List.append_assoc] using
        (List.perm_append_comm (l₁ := values s y) (l₂ := values s x)).append_right (values s tail)
  | _ => rw [insert.eq_def] at h; simp at h; subst z; simp [values]

private theorem sort_values (xs z : LiftTree) (h : sort ord a xs = ok z) :
    (values s z).Perm (values s xs) := by
  induction xs generalizing z with
  | Cons x tail _ ih =>
    rw [sort.eq_def] at h
    obtain ⟨t, ht, h⟩ := splitBind h
    exact (insert_values s _ _ _ h).trans ((ih _ ht).append_left _)
  | _ => rw [sort.eq_def] at h; simp at h; subst z; rfl

private theorem same_values {x y : LiftTree} (h : same x y = ok true) :
    x = y := by
  induction x generalizing y <;> cases y <;> rw [same.eq_def] at h <;> simp at h ⊢
  · exact h
  · split at h <;> simp_all
    aesop
  · split at h <;> simp_all
    aesop
  · obtain ⟨b, hb, h⟩ := splitBind h
    cases b <;> simp at h
    exact ⟨by aesop, by aesop⟩

private theorem normalized {defs : Aeneas.Std.Slice LiftTree} {scope fuel depth : Usize}
    {tree out : LiftTree} {remaining : Usize}
    (h : normalize ord a tree defs scope fuel depth = ok (some (out, remaining))) :
    Source s defs.val scope tree (values s out) := by
  induction eq : depth.val using Nat.strongRecOn generalizing tree scope fuel depth out remaining with
  | ind n ih =>
    rw [cedar_checking.core.lifted.normalize.eq_def] at h
    split at h
    · simp at h
    split at h
    · simp at h
    obtain ⟨r, _, h⟩ := splitBind h
    obtain ⟨d, hd, h⟩ := splitBind h
    have sub := UScalar.sub_equiv depth 1#usize
    rw [hd] at sub
    have less : d.val < n := by have := sub.2.1; scalar_tac
    cases tree with
    | Leaf i => simp at h; obtain ⟨rfl, _⟩ := h; exact .leaf
    | Nil => simp at h; obtain ⟨rfl, _⟩ := h; exact .nil
    | Reference i id =>
      simp only [] at h
      split at h
      · rename_i inside
        split at h
        · rename_i bound
          have ib : i.val < defs.val.length := by scalar_tac
          have idx : Slice.index_usize defs i = ok defs.val[i.val] := by
            simp [Slice.index_usize, Slice.getElem?_Usize_eq, ib]
          simp only [idx, bind_ok] at h
          exact .bound inside (List.getElem?_eq_getElem ib) (ih _ less h rfl)
        · rename_i outOfBounds
          simp at h; obtain ⟨rfl, _⟩ := h
          have ib : defs.val.length ≤ i.val := by scalar_tac
          exact .unbound (.inr (List.getElem?_eq_none ib))
      · rename_i late
        simp at h; obtain ⟨rfl, _⟩ := h
        exact .unbound (.inl late)
    | Ordered tag children =>
      obtain ⟨ov, hv, h⟩ := splitBind h
      rcases ov with _ | ⟨v, k⟩ <;> simp at h
      obtain ⟨rfl, _⟩ := h
      exact .ordered (ih _ less hv rfl)
    | Commutative tag children =>
      obtain ⟨ov, hv, h⟩ := splitBind h
      rcases ov with _ | ⟨v, k⟩ <;> simp at h
      obtain ⟨ys, hy, h⟩ := splitBind h
      simp at h; obtain ⟨rfl, _⟩ := h
      have p := sort_values s _ _ hy
      change Source s defs.val scope (.Commutative tag children) [s.commutative tag (values s ys)]
      rw [(Multiset.coe_eq_coe.mpr p)]
      exact .commutative (ih _ less hv rfl)
    | Cons left right =>
      obtain ⟨ov, hl, h⟩ := splitBind h
      rcases ov with _ | ⟨l, k⟩ <;> simp at h
      obtain ⟨ov, hr, h⟩ := splitBind h
      rcases ov with _ | ⟨r, k'⟩ <;> simp at h
      obtain ⟨rfl, _⟩ := h
      exact .cons (ih _ less hl rfl) (ih _ less hr rfl)

/-- The input and the substituted candidate have the same meaning in every
    interpretation of the ordered and commutative constructors. -/
theorem lifted_definitions_spec (input reduced : LiftTree) (defs : Aeneas.Std.Slice LiftTree)
    (h : check ord a input reduced defs = ok (some true)) :
    ∃ result, Source s defs.val 0#usize input result ∧
      Source s defs.val defs.len reduced result := by
  unfold check at h
  obtain ⟨ov, hi, h⟩ := splitBind h
  rcases ov with _ | ⟨x, k⟩ <;> simp at h
  obtain ⟨ov, hr, h⟩ := splitBind h
  rcases ov with _ | ⟨y, l⟩ <;> simp at h
  obtain ⟨b, hb, h⟩ := splitBind h
  simp at h; subst b
  have eq := same_values hb
  subst y
  exact ⟨_, normalized s hi, normalized s hr⟩

end Cedar.Verified.Checking.Lifted
