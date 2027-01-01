module

public import Verin.Rules.ListEvaluation
public import Verin.Rules.Piecewise

public section
namespace Verin.Rules

@[expose] def ConditionPass (c : Option Prop) : Prop := ∃ p, c = some p ∧ p

@[expose] def ConditionsPass (cs : List (Option Prop)) : Prop := ∀ c ∈ cs, ConditionPass c

@[expose] noncomputable def guardList {α : Type} (cs : List (Option Prop)) (v : Option α) : Option α :=
  guardValue (ConditionsPass cs) v

private theorem passCons (c : Option Prop) (cs : List (Option Prop)) :
    ConditionsPass (c :: cs) ↔ ConditionPass c ∧ ConditionsPass cs := by
  simp [ConditionsPass]

private theorem passAppend (cs ds : List (Option Prop)) :
    ConditionsPass (cs ++ ds) ↔ ConditionsPass cs ∧ ConditionsPass ds := by
  exact List.forall_mem_append

private theorem passGuard (cs : List (Option Prop)) (c : Option Prop) :
    ConditionPass (guardList cs c) ↔ ConditionsPass cs ∧ ConditionPass c := by
  classical
  by_cases h : ConditionsPass cs <;> simp [guardList, guardValue, h, ConditionPass]

private theorem passFlatMap {α : Type} (f : α → List (Option Prop)) (xs : List α) :
    ConditionsPass (xs.flatMap f) ↔ ∀ x ∈ xs, ConditionsPass (f x) := by
  simp only [ConditionsPass, List.mem_flatMap]
  exact ⟨fun h x hx c hc => h c ⟨x, hx, hc⟩,
    fun h c ⟨x, hx, hc⟩ => h x hx c hc⟩

/-- A strict call needs all its argument guards, independently of any
    additional domain condition of the head. Non-strict heads do not use
    this theorem. -/
theorem liftArgumentGuards {α β : Type} (f : List α → Option β)
    (args : List (List (Option Prop) × Option α)) :
    strictListValue f (args.map fun p => guardList p.1 p.2) =
      guardList (args.flatMap Prod.fst) (strictListValue f (args.map Prod.snd)) := by
  classical
  by_cases h : ConditionsPass (args.flatMap Prod.fst)
  · conv_rhs => simp only [guardList, guardValue, ite_eq_left_iff.mpr (fun hn => (hn h).elim)]
    congr 1
    apply List.map_congr_left
    intro p hp
    have hg := (passFlatMap _ _).mp h p hp
    simp [guardList, guardValue, hg]
  · conv_rhs => simp only [guardList, guardValue, ite_eq_right_iff.mpr (fun hp => (h hp).elim)]
    let vs := args.map fun p => guardList p.1 p.2
    change strictListValue f vs = none
    cases hs : strictListSequence vs with
    | none => simp [strictListValue, hs]
    | some xs =>
      exfalso
      apply h
      refine (passFlatMap _ _).mpr fun p hp => ?_
      have hv : guardList p.1 p.2 ∈ vs := List.mem_map_of_mem hp
      rw [(strictListSequenceSome _ _).mp hs, List.mem_map] at hv
      obtain ⟨a, _, ha⟩ := hv
      by_contra hn
      simp [guardList, guardValue, hn] at ha

/-- Merge result guards and lift guards of conditions, testing their
    underlying propositions as well as the conditions on their definition. -/
theorem mergeGuardLists {α : Type} (v : Option α) (inner : List (Option Prop))
    (tests : List (List (Option Prop) × Option Prop)) :
    guardList (tests.map fun p => guardList p.1 p.2) (guardList inner v) =
      guardList (inner ++ tests.flatMap fun p => p.1 ++ [p.2]) v := by
  classical
  have e : ConditionsPass (tests.map fun p => guardList p.1 p.2) ↔
      ConditionsPass (tests.flatMap fun p => p.1 ++ [p.2]) := by
    rw [passFlatMap]
    change (∀ c ∈ tests.map (fun p => guardList p.1 p.2), ConditionPass c) ↔ _
    have ep (c : Option Prop) : ConditionsPass [c] ↔ ConditionPass c := by simp [ConditionsPass]
    simp only [List.forall_mem_map, passGuard, passAppend, ep]
  change guardValue (ConditionsPass (tests.map fun p => guardList p.1 p.2))
      (guardValue (ConditionsPass inner) v) =
    guardValue (ConditionsPass (inner ++ tests.flatMap fun p => p.1 ++ [p.2])) v
  rw [propext e, propext (passAppend _ _)]
  unfold guardValue
  split <;> split <;> simp_all

theorem permuteGuards {α : Type} (v : Option α) {cs ds : List (Option Prop)}
    (h : cs.Perm ds) : guardList cs v = guardList ds v := by
  have e : ∀ c, c ∈ cs ↔ c ∈ ds := fun _ => h.mem_iff
  simp only [guardList, ConditionsPass, e]

/-- The list is normally sorted before duplicate deletion, so each
    duplicate has an adjacent representative. Only a defined, proved-true
    test may be deleted without a representative. -/
inductive GuardDrops : List (Option Prop) → List (Option Prop) → Prop
  | done : GuardDrops [] []
  | keep {c cs ds} : GuardDrops cs ds → GuardDrops (c :: cs) (c :: ds)
  | trueTest {p cs ds} : p → GuardDrops cs ds → GuardDrops (some p :: cs) ds
  | duplicate {c cs ds} : GuardDrops (c :: cs) ds → GuardDrops (c :: c :: cs) ds

theorem dropGuardConditions {α : Type} (v : Option α) {cs ds : List (Option Prop)}
    (h : GuardDrops cs ds) : guardList cs v = guardList ds v := by
  have e : ConditionsPass cs ↔ ConditionsPass ds := by
    induction h with
    | done => rfl
    | keep _ ih => simp only [passCons, ih]
    | @trueTest p _ _ hp _ ih =>
      have ht : ConditionPass (some p) := ⟨p, rfl, hp⟩
      simpa only [passCons, ht, true_and] using ih
    | duplicate _ ih => simpa only [passCons, ← and_assoc, and_self] using ih
  rw [guardList, guardList, e]

/-- Construction rejects a literal false guard rather than returning an
    expression. Its denotation at the failure point is undefined. -/
theorem falseGuard {α : Type} (v : Option α) (cs : List (Option Prop))
    (h : some False ∈ cs) : guardList cs v = none := by
  have hp : ¬ ConditionsPass cs := fun hc => by simpa [ConditionPass] using hc (some False) h
  simp [guardList, guardValue, hp]

example := liftArgumentGuards (fun xs : List Nat => some xs.sum)
  [([some True], some 1), ([none], some 2), ([], none)]
example := mergeGuardLists (some 2) [none] [([some True], some False)]
example := permuteGuards (some 2) ([some True, none, some True].reverse_perm)
example : guardList [some (1 < 2), none, none] (some 2) = guardList [none] (some 2) :=
  dropGuardConditions _ (.trueTest (by decide) (.duplicate (.keep .done)))
example := falseGuard (none : Option Nat) [none, some False] (by simp)

end Verin.Rules
