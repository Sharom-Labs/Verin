module

public import Verin.Rules.ListEvaluation
public import Verin.Rules.Piecewise

public section
namespace Verin.Rules

theorem sumListAppend {α : Type*} [AddMonoid α] (xs ys : List (Option α)) :
    sumListValue (xs ++ ys) = (sumListValue xs).bind
      fun a => (sumListValue ys).map (a + ·) := by
  cases h : strictListSequence xs <;> cases k : strictListSequence ys <;>
    simp [sumListValue, strictListValue, strictListSequenceAppend, h, k, List.sum_append]

theorem productListAppend {α : Type*} [Monoid α] (xs ys : List (Option α)) :
    productListValue (xs ++ ys) = (productListValue xs).bind
      fun a => (productListValue ys).map (a * ·) := by
  cases h : strictListSequence xs <;> cases k : strictListSequence ys <;>
    simp [productListValue, strictListValue, strictListSequenceAppend, h, k, List.prod_append]

theorem addFlattenList {α : Type*} [AddMonoid α] (chunks : List (List (Option α))) :
    sumListValue (chunks.map sumListValue) = sumListValue chunks.flatten := by
  induction chunks with
  | nil => rfl
  | cons xs chunks ih =>
    rw [List.map_cons, sumListCons, ih, List.flatten_cons, sumListAppend]

theorem multiplyFlattenList {α : Type*} [Monoid α] (chunks : List (List (Option α))) :
    productListValue (chunks.map productListValue) = productListValue chunks.flatten := by
  induction chunks with
  | nil => rfl
  | cons xs chunks ih =>
    rw [List.map_cons, productListCons, ih, List.flatten_cons, productListAppend]

/-- A condition fold tries tests in order. `conj = true` selects conjunction. -/
@[expose] noncomputable def conditionListValue (conj : Bool) : List (Option Prop) → Option Prop
  | [] => some (if conj then True else False)
  | none :: _ => none
  | some c :: cs => by
    classical
    exact if (if conj then ¬c else c) then some (if conj then False else True)
      else conditionListValue conj cs

open Classical in
private theorem conditionListAppend (conj : Bool) (xs ys : List (Option Prop)) :
    conditionListValue conj (xs ++ ys) =
      (conditionListValue conj xs).bind fun c =>
        if (if conj then ¬c else c) then some (if conj then False else True)
        else conditionListValue conj ys := by
  classical
  induction xs with
  | nil => cases conj <;> simp [conditionListValue]
  | cons x xs ih =>
    cases x with
    | none => rfl
    | some p =>
      by_cases h : (if conj then ¬p else p)
      · cases conj <;> simp_all [conditionListValue]
      · simpa only [List.cons_append, conditionListValue, ite_eq_right h] using ih

private theorem conditionFlattenList (conj : Bool) (chunks : List (List (Option Prop))) :
    conditionListValue conj (chunks.map (conditionListValue conj)) =
      conditionListValue conj chunks.flatten := by
  classical
  induction chunks with
  | nil => rfl
  | cons cs chunks ih =>
    rw [List.map_cons, List.flatten_cons, conditionListAppend, ← ih]
    cases conditionListValue conj cs <;> rfl

theorem andFlattenList (chunks : List (List (Option Prop))) :
    conditionListValue true (chunks.map (conditionListValue true)) =
      conditionListValue true chunks.flatten := conditionFlattenList true chunks

theorem orFlattenList (chunks : List (List (Option Prop))) :
    conditionListValue false (chunks.map (conditionListValue false)) =
      conditionListValue false chunks.flatten := conditionFlattenList false chunks

example := sumListAppend [some 0, none] [some 3]
example := productListAppend [some 0, none] [some 3]
example := addFlattenList [[some 2, none], [], [some 2]]
example := multiplyFlattenList [[some 2, none], [], [some 2]]
example := andFlattenList [[some False, none], [some True]]
example := orFlattenList [[some True, none], [some False]]

/-- A right-hand absorbing test cannot erase an earlier test guarded by
    `y ≠ 0`, as seen at `y = 0`. -/
example (y : ℤ) (hy : y = 0) :
    conditionListValue true [guardCondition (y ≠ 0) (some True), some False] ≠ some False := by
  simp [hy, conditionListValue, guardCondition]

/-- Moving a guard from an unvisited test outside the call changes its domain. -/
example (y : ℤ) (hy : y = 0) :
    conditionListValue true [some False, guardCondition (y ≠ 0) (some True)] ≠
      guardCondition (y ≠ 0) (conditionListValue true [some False, some True]) := by
  simp [hy, conditionListValue, guardCondition]

set_option maxRecDepth 4096 in
example : sumListValue ((List.replicate 100 [some (2 : Nat), some 2]).map sumListValue) =
    some 400 := by
  rw [addFlattenList]
  rfl

end Verin.Rules
