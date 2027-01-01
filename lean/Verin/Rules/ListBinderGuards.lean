module

public import Verin.Rules.ListGuards

/-! Conditions in the body of a call that binds variables. One that does not
    mention them holds for all of their values or for none, so it is a
    condition of the whole call. One that mentions them is not. -/
public section
namespace Verin.Rules

/-- `binder` maps the body, as a function of the bound variables, to the
    value of the call. All that is asked of it is that a body without any
    value gives none. -/
theorem independentBinderGuards {α β γ : Type} (binder : (α → Option β) → Option γ)
    (nowhere : binder (fun _ => none) = none) (cs : List (Option Prop))
    (own : α → List (Option Prop)) (body : α → Option β) :
    binder (fun x => guardList (cs ++ own x) (body x)) =
      guardList cs (binder fun x => guardList (own x) (body x)) := by
  classical
  have split (x : α) : ConditionsPass (cs ++ own x) ↔
      ConditionsPass cs ∧ ConditionsPass (own x) := List.forall_mem_append
  by_cases h : ConditionsPass cs
  · have e : (fun x => guardList (cs ++ own x) (body x)) =
        fun x => guardList (own x) (body x) := by
      funext x
      have p : ConditionsPass (cs ++ own x) = ConditionsPass (own x) :=
        propext ((split x).trans (and_iff_right h))
      rw [guardList, guardList, p]
    rw [e]
    simp only [guardList, guardValue, ite_eq_left h]
  · have e : (fun x => guardList (cs ++ own x) (body x)) = fun _ => none := by
      funext x
      rw [guardList, guardValue, ite_eq_right fun p => h ((split x).mp p).1]
    rw [e, nowhere]
    simp only [guardList, guardValue, ite_eq_right h]

open Classical in
/-- `for_all` and `exists`: undefined where the body is for some value. -/
@[expose] noncomputable def quantifierValue {α : Type} (all : Bool) (body : α → Option Prop) :
    Option Prop :=
  if ∀ x, (body x).isSome then
    some (if all then ∀ x, ConditionPass (body x) else ∃ x, ConditionPass (body x))
  else none

/-- The symbols of a quantifier range over nonempty sets. -/
theorem quantifierGuards {α : Type} [Nonempty α] (all : Bool) (cs : List (Option Prop))
    (own : α → List (Option Prop)) (body : α → Option Prop) :
    quantifierValue all (fun x => guardList (cs ++ own x) (body x)) =
      guardList cs (quantifierValue all fun x => guardList (own x) (body x)) := by
  refine independentBinderGuards (quantifierValue all) ?_ cs own body
  obtain ⟨x⟩ := ‹Nonempty α›
  exact ite_eq_right fun h => Bool.false_ne_true (h x)

/-- `for_all(x, 1 = 1 where x ≠ 0)` is undefined; with the condition outside,
    it would be true at the points where an unrelated `x` is not 0. -/
example : quantifierValue true (fun x : ℤ => guardList [some (x ≠ 0)] (some True)) = none := by
  refine ite_eq_right fun h => ?_
  have h0 := h 0
  simp [guardList, guardValue, ConditionsPass, ConditionPass] at h0

end Verin.Rules
