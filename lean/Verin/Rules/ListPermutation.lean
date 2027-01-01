module

public import Verin.Rules.ListEvaluation

public section
namespace Verin.Rules

theorem strictListSequencePermute {α : Type*} {xs ys : List (Option α)}
    (h : xs.Perm ys) :
    Option.Rel List.Perm (strictListSequence xs) (strictListSequence ys) := by
  induction h with
  | nil => exact .some .nil
  | @cons x xs ys _ ih =>
    cases x with
    | none => exact .none
    | some x =>
      simp only [strictListSequence]
      generalize strictListSequence xs = a at ih ⊢
      generalize strictListSequence ys = b at ih ⊢
      cases ih with
      | none => exact .none
      | some h => exact .some (h.cons x)
  | swap x y xs =>
    cases x <;> cases y <;> cases h : strictListSequence xs <;>
      simp only [strictListSequence, h, Option.bind_some, Option.bind_none,
        Option.map_none, Option.map_some] <;>
      first | exact .none | exact .some (.swap ..)
  | @trans xs ys zs _ _ hl hr =>
    generalize strictListSequence xs = a at hl ⊢
    generalize strictListSequence ys = b at hl hr
    generalize strictListSequence zs = c at hr ⊢
    cases hl with
    | none => cases hr; exact .none
    | some h => cases hr with | some k => exact .some (h.trans k)

theorem addPermuteList {α : Type*} [AddCommMonoid α] {xs ys : List (Option α)}
    (h : xs.Perm ys) : sumListValue xs = sumListValue ys := by
  unfold sumListValue strictListValue
  have e := strictListSequencePermute h
  generalize strictListSequence xs = a at e ⊢
  generalize strictListSequence ys = b at e ⊢
  cases e with
  | none => rfl
  | some h => exact congrArg some h.sum_eq

theorem multiplyPermuteList {α : Type*} [CommMonoid α] {xs ys : List (Option α)}
    (h : xs.Perm ys) : productListValue xs = productListValue ys := by
  unfold productListValue strictListValue
  have e := strictListSequencePermute h
  generalize strictListSequence xs = a at e ⊢
  generalize strictListSequence ys = b at e ⊢
  cases e with
  | none => rfl
  | some h => exact congrArg some h.prod_eq

/-- An interleaving witness reads the result and both source runs from left
    to right. It does not move elements one adjacent position at a time. -/
inductive ListInterleave {α : Type*} : List α → List α → List α → Prop
  | done : ListInterleave [] [] []
  | left {x xs ys zs} : ListInterleave xs ys zs → ListInterleave (x :: xs) ys (x :: zs)
  | right {y xs ys zs} : ListInterleave xs ys zs → ListInterleave xs (y :: ys) (y :: zs)

theorem interleavePerm {α : Type*} {xs ys zs : List α} (h : ListInterleave xs ys zs) :
    (xs ++ ys).Perm zs := by
  induction h with
  | done => exact .nil
  | left _ ih => exact ih.cons _
  | right _ ih => exact List.perm_middle.trans (ih.cons _)

example := strictListSequencePermute ([some 2, none, some 2].reverse_perm)
example := addPermuteList ([some 2, none, some 2].reverse_perm)
example := multiplyPermuteList ([some 2, none, some 2].reverse_perm)
example : ([1, 2] ++ [3, 4]).Perm [1, 3, 2, 4] :=
  interleavePerm (.left (.right (.left (.right .done))))

set_option maxRecDepth 4096 in
example : sumListValue ((List.replicate 100 (some (2 : Nat)) ++
    List.replicate 100 (some 3)).reverse) = some 500 := by
  rw [addPermuteList (List.reverse_perm _)]
  rfl

end Verin.Rules
