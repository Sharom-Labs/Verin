module

public import Verin.Rules.ListGuardCongruence

/-! The three values of a condition are true, false, and undefined (`none`),
    and a strict call is undefined where an argument is. What follows for a
    call whose arguments are rewritten under a condition, and for a call that
    is kept with a condition. -/
public section
namespace Verin.Rules

/-- One undefined argument makes a strict call undefined, whatever the
    others are. -/
theorem undefinedArgument {α β : Type} (f : List α → Option β) {args : List (Option α)}
    (h : none ∈ args) : strictListValue f args = none := by
  cases hs : strictListSequence args with
  | none =>
    rw [strictListValue, hs]
    rfl
  | some xs =>
    rw [(strictListSequenceSome _ _).mp hs] at h
    obtain ⟨x, _, hx⟩ := List.mem_map.mp h
    exact absurd hx (Option.some_ne_none x)

/-- The conditions of the arguments move to the result, and the arguments are
    rewritten there. The new arguments have to agree with the old ones only
    where the conditions pass and every argument is defined. Where one is
    undefined, a new one has to be undefined as well, not the same one. -/
theorem strictCallUnderConditions {α β : Type} (f : List α → Option β)
    (args : List (List (Option Prop) × Option α)) {new : List (Option α)}
    (same : ConditionsPass (args.flatMap Prod.fst) → none ∉ args.map Prod.snd →
      args.map Prod.snd = new)
    (undefined : ConditionsPass (args.flatMap Prod.fst) → none ∈ args.map Prod.snd →
      none ∈ new) :
    strictListValue f (args.map fun p => guardList p.1 p.2) =
      guardList (args.flatMap Prod.fst) (strictListValue f new) := by
  classical
  refine (liftArgumentGuards f args).trans ?_
  by_cases pass : ConditionsPass (args.flatMap Prod.fst)
  · by_cases missing : none ∈ args.map Prod.snd
    · rw [undefinedArgument f missing, undefinedArgument f (undefined pass missing)]
    · rw [same pass missing]
  · simp [guardList, guardValue, pass]

/-- A strict call may be kept with conditions that its function needs: they
    have to hold wherever the arguments are defined and the function has a
    value there. Elsewhere the call is undefined already. -/
theorem strictCallConditions {α β : Type} (f : List α → Option β) (args : List (Option α))
    (cs : List (Option Prop))
    (needed : ∀ xs, args = xs.map some → (f xs).isSome → ConditionsPass cs) :
    guardList cs (strictListValue f args) = strictListValue f args :=
  conditionOfKeptCall cs _ fun h =>
    let ⟨xs, e, defined⟩ := (strictListDomain f args).mp h
    needed xs e defined

end Verin.Rules
