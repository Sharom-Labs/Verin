module

public import Verin.Rules.ListGuards

/-! What may change under conditions: wherever they fail, both sides are
    undefined, so only their passing points matter. -/
public section
namespace Verin.Rules

/-- The head need not be strict. -/
theorem guardedCallCongruence {α β : Type} (cs : List (Option Prop))
    (f : List (Option α) → Option β) {xs ys : List (Option α)}
    (h : ConditionsPass cs → xs = ys) : guardList cs (f xs) = guardList cs (f ys) := by
  classical
  by_cases hc : ConditionsPass cs
  · rw [h hc]
  · simp [guardList, guardValue, hc]

/-- The conditions of the arguments move to the result, and the arguments
    are rewritten where those conditions hold. That each new argument equals
    the old one there is the hypothesis, not a consequence. -/
theorem argumentsUnderConditions {α β : Type} (f : List α → Option β)
    (args : List (List (Option Prop) × Option α)) {ys : List (Option α)}
    (h : ConditionsPass (args.flatMap Prod.fst) → args.map Prod.snd = ys) :
    strictListValue f (args.map fun p => guardList p.1 p.2) =
      guardList (args.flatMap Prod.fst) (strictListValue f ys) :=
  (liftArgumentGuards f args).trans (guardedCallCongruence _ (strictListValue f) h)

/-- A condition may be attached to a call that is undefined where the
    condition fails. -/
theorem conditionOfKeptCall {α : Type} (cs : List (Option Prop)) (v : Option α)
    (h : v.isSome → ConditionsPass cs) : guardList cs v = v := by
  classical
  by_cases hc : ConditionsPass cs
  · simp [guardList, guardValue, hc]
  · cases v with
    | none => simp [guardList, guardValue]
    | some a => exact (hc (h rfl)).elim

end Verin.Rules
