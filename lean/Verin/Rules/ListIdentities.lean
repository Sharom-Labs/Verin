module

public import Verin.Rules.ListEvaluation

public section
namespace Verin.Rules

/-- An ordered witness for deleting literal, defined identity values. -/
inductive EraseIdentities {α : Type*} (unit : α) : List (Option α) → List (Option α) → Prop
  | done : EraseIdentities unit [] []
  | keep {x xs ys} : EraseIdentities unit xs ys → EraseIdentities unit (x :: xs) (x :: ys)
  | drop {xs ys} : EraseIdentities unit xs ys → EraseIdentities unit (some unit :: xs) ys

theorem removeZeros {α : Type*} [AddMonoid α] {xs ys : List (Option α)}
    (h : EraseIdentities 0 xs ys) : sumListValue xs = sumListValue ys := by
  induction h with
  | done => rfl
  | keep _ ih => rw [sumListCons, sumListCons, ih]
  | drop _ ih =>
    rw [sumListCons, ih]
    cases sumListValue ys <;> simp

theorem removeOnes {α : Type*} [Monoid α] {xs ys : List (Option α)}
    (h : EraseIdentities 1 xs ys) : productListValue xs = productListValue ys := by
  induction h with
  | done => rfl
  | keep _ ih => rw [productListCons, productListCons, ih]
  | drop _ ih =>
    rw [productListCons, ih]
    cases productListValue ys <;> simp

theorem emptySumValue {α : Type*} [AddMonoid α] : sumListValue ([] : List (Option α)) = some 0 := rfl

theorem emptyProductValue {α : Type*} [Monoid α] :
    productListValue ([] : List (Option α)) = some 1 := rfl

theorem singletonSumValue {α : Type*} [AddMonoid α] (x : Option α) : sumListValue [x] = x := by
  cases x <;> simp [sumListCons, emptySumValue]

theorem singletonProductValue {α : Type*} [Monoid α] (x : Option α) : productListValue [x] = x := by
  cases x <;> simp [productListCons, emptyProductValue]

example : sumListValue [some (0 : Int), none, some 0] = none :=
  (removeZeros (.drop (.keep (.drop .done)))).trans (singletonSumValue none)
example : productListValue [some (1 : Int), some 1] = some 1 :=
  (removeOnes (.drop (.drop .done))).trans emptyProductValue
example := @emptySumValue Nat _
example := @emptyProductValue Nat _
example := singletonSumValue (some (2 : Nat))
example := singletonProductValue (none : Option Nat)

end Verin.Rules
