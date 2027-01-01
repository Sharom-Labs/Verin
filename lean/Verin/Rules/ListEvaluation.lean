module

public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Strict calls evaluate all operands before applying the head. In
    particular a zero value does not stand in for an undefined operand. -/
public section
namespace Verin.Rules

@[expose] def strictListSequence {α : Type*} : List (Option α) → Option (List α)
  | [] => some []
  | x :: xs => x.bind fun a => (strictListSequence xs).map (a :: ·)

@[expose] def strictListValue {α β : Type*} (f : List α → Option β)
    (xs : List (Option α)) : Option β := (strictListSequence xs).bind f

@[expose] def sumListValue {α : Type*} [AddMonoid α] (xs : List (Option α)) : Option α :=
  strictListValue (some ∘ List.sum) xs

@[expose] def productListValue {α : Type*} [Monoid α] (xs : List (Option α)) : Option α :=
  strictListValue (some ∘ List.prod) xs

theorem strictListSequenceSome {α : Type*} (xs : List (Option α)) (ys : List α) :
    strictListSequence xs = some ys ↔ xs = ys.map some := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [strictListSequence]
  | cons x xs ih =>
    cases x with
    | none => cases ys <;> simp [strictListSequence]
    | some x =>
      cases h : strictListSequence xs with
      | none =>
        cases ys with
        | nil => simp [strictListSequence, h]
        | cons y ys => simp [strictListSequence, h, ← ih ys]
      | some zs =>
        cases ys with
        | nil => simp [strictListSequence, h]
        | cons y ys => simp [strictListSequence, h, ← ih ys]

theorem strictListDomain {α β : Type*} (f : List α → Option β) (xs : List (Option α)) :
    (strictListValue f xs).isSome ↔ ∃ ys, xs = ys.map some ∧ (f ys).isSome := by
  cases h : strictListSequence xs with
  | none => simp [strictListValue, h, ← strictListSequenceSome]
  | some ys => simp [strictListValue, h, ← strictListSequenceSome]

theorem strictListSequenceAppend {α : Type*} (xs ys : List (Option α)) :
    strictListSequence (xs ++ ys) = (strictListSequence xs).bind
      fun as => (strictListSequence ys).map (as ++ ·) := by
  induction xs with
  | nil => cases h : strictListSequence ys <;> simp [strictListSequence, h]
  | cons x xs ih =>
    cases x <;> cases h : strictListSequence xs <;> cases k : strictListSequence ys <;>
      simp [strictListSequence, ih, h, k]

theorem sumListCons {α : Type*} [AddMonoid α] (x : Option α) (xs : List (Option α)) :
    sumListValue (x :: xs) = x.bind fun a => (sumListValue xs).map (a + ·) := by
  cases x <;> cases h : strictListSequence xs <;>
    simp [sumListValue, strictListValue, strictListSequence, h]

theorem productListCons {α : Type*} [Monoid α] (x : Option α) (xs : List (Option α)) :
    productListValue (x :: xs) = x.bind fun a => (productListValue xs).map (a * ·) := by
  cases x <;> cases h : strictListSequence xs <;>
    simp [productListValue, strictListValue, strictListSequence, h]

example := (strictListSequenceSome [some 3, some 3] [3, 3]).mpr rfl
example := strictListDomain (fun xs : List Nat => some xs.sum) [some 2, none]
example := strictListSequenceAppend [some 3, none] [some 4]
example := sumListCons (some 3) [none]
example := productListCons (some 0) [none]

end Verin.Rules
