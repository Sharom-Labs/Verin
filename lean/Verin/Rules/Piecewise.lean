module

public import Mathlib.Data.List.Basic

/-! Piecewise values: ordered branches, each a condition and a value, tried
    in order. A condition is `none` where it is undefined, a value `none`
    where it is undefined; the first condition that holds chooses its value,
    an undefined condition reached makes the whole undefined, and with no
    condition holding the whole is undefined (`none`). The otherwise branch
    is a final condition `True`. Connectives in conditions read left to
    right: `andThen c d` is false where `c` is, without asking `d`. -/
public section
namespace Verin.Rules

open Classical in
/-- The value of a piecewise value: the first branch whose condition holds. -/
@[expose] noncomputable def choose {α : Type} : List (Option Prop × Option α) → Option α
  | [] => none
  | (none, _) :: _ => none
  | (some c, v) :: rest => if c then v else choose rest

open Classical in
/-- A value with a guard: undefined where the guard fails. -/
@[expose] noncomputable def guardValue {α : Type} (g : Prop) (v : Option α) : Option α :=
  if g then v else none

open Classical in
/-- A condition with a guard. -/
@[expose] noncomputable def guardCondition (g : Prop) (c : Option Prop) : Option Prop :=
  if g then c else none

open Classical in
/-- `c ∧ d`, left to right: `d` is asked only where `c` holds. -/
@[expose] noncomputable def andThen (c : Prop) (d : Option Prop) : Option Prop :=
  if c then d else some False

theorem piecewiseConsFalse {α : Type} (c : Prop) (v : Option α) (rest) (h : ¬c) :
    choose ((some c, v) :: rest) = choose rest := by
  simp [choose, h]

theorem piecewiseConsTrue {α : Type} (c : Prop) (v : Option α) (rest) (h : c) :
    choose ((some c, v) :: rest) = v := by
  simp [choose, h]

/-- A branch whose condition is proved false is dropped. -/
theorem piecewiseDropFalse {α : Type} (pre post : List (Option Prop × Option α))
    (c : Prop) (v : Option α) (h : ¬c) :
    choose (pre ++ (some c, v) :: post) = choose (pre ++ post) := by
  induction pre with
  | nil => exact piecewiseConsFalse c v post h
  | cons b pre ih =>
    obtain ⟨k, w⟩ := b
    cases k with
    | none => rfl
    | some d => by_cases hd : d <;> simp [choose, hd, ih]

/-- A branch whose condition is proved true ends the value: it becomes the
    otherwise branch. -/
theorem piecewiseEndTrue {α : Type} (pre post : List (Option Prop × Option α))
    (c : Prop) (v : Option α) (h : c) :
    choose (pre ++ (some c, v) :: post) = choose (pre ++ [(some True, v)]) := by
  induction pre with
  | nil => simp [choose, h]
  | cons b pre ih =>
    obtain ⟨k, w⟩ := b
    cases k with
    | none => rfl
    | some d => by_cases hd : d <;> simp [choose, hd, ih]

/-- A guarded condition proved true: its guards go to its value, which
    becomes the otherwise branch. -/
theorem piecewiseEndGuardedTrue {α : Type} (pre post : List (Option Prop × Option α))
    (g c : Prop) (v : Option α) (h : c) :
    choose (pre ++ (guardCondition g (some c), v) :: post) =
      choose (pre ++ [(some True, guardValue g v)]) := by
  induction pre with
  | nil => by_cases hg : g <;> simp [choose, guardCondition, guardValue, hg, h]
  | cons b pre ih =>
    obtain ⟨k, w⟩ := b
    cases k with
    | none => rfl
    | some d => by_cases hd : d <;> simp [choose, hd, ih]

/-- A branch repeating an earlier condition can never be chosen. -/
theorem piecewiseDropRepeated {α : Type} (pre mid post : List (Option Prop × Option α))
    (k : Option Prop) (v w : Option α) :
    choose (pre ++ (k, v) :: mid ++ (k, w) :: post) =
      choose (pre ++ (k, v) :: mid ++ post) := by
  induction pre with
  | nil =>
    cases k with
    | none => rfl
    | some c =>
      by_cases hc : c
      · simp [choose, hc]
      · show choose ((some c, v) :: (mid ++ (some c, w) :: post)) =
          choose ((some c, v) :: (mid ++ post))
        rw [piecewiseConsFalse c v _ hc, piecewiseConsFalse c v _ hc]
        exact piecewiseDropFalse mid post c w hc
  | cons b pre ih =>
    obtain ⟨j, x⟩ := b
    cases j with
    | none => rfl
    | some d => by_cases hd : d <;> simp_all [choose]

/-- Adjacent branches with the same value merge: the second is reached
    only where the first is false. -/
theorem piecewiseMergeAdjacent {α : Type} (pre post : List (Option Prop × Option α))
    (c d : Prop) (v : Option α) :
    choose (pre ++ (some c, v) :: (some d, v) :: post) =
      choose (pre ++ (some (c ∨ d), v) :: post) := by
  induction pre with
  | nil => by_cases hc : c <;> by_cases hd : d <;> simp [choose, hc, hd]
  | cons b pre ih =>
    obtain ⟨k, w⟩ := b
    cases k with
    | none => rfl
    | some e => by_cases he : e <;> simp [choose, he, ih]

theorem piecewiseAllFalse {α : Type} (inner rest : List (Option Prop × Option α)) :
    choose (inner.map (fun b => (some False, b.2)) ++ rest) = choose rest := by
  induction inner with
  | nil => rfl
  | cons b inner ih => simpa [choose] using ih

theorem piecewiseAndThenTrue {α : Type} (c : Prop) (h : c) (inner : List (Option Prop × Option α)) :
    inner.map (fun b => (andThen c b.1, b.2)) = inner := by
  induction inner with
  | nil => rfl
  | cons b inner ih => simp [andThen, h]

theorem piecewiseAndThenFalse {α : Type} (c : Prop) (h : ¬c) (inner : List (Option Prop × Option α)) :
    inner.map (fun b => (andThen c b.1, b.2)) = inner.map (fun b => (some False, b.2)) := by
  induction inner with
  | nil => rfl
  | cons b inner ih => simp [andThen, h]

/-- A total inner piecewise value (with an otherwise branch) is spliced in:
    its conditions are read after the outer one. -/
theorem piecewiseSpliceTotal {α : Type} (pre inner post : List (Option Prop × Option α))
    (c : Prop) (w : Option α) :
    choose (pre ++ (some c, choose (inner ++ [(some True, w)])) :: post) =
      choose (pre ++ inner.map (fun b => (andThen c b.1, b.2)) ++ (some c, w) :: post) := by
  induction pre with
  | nil =>
    by_cases hc : c
    · rw [piecewiseAndThenTrue c hc, List.nil_append, List.nil_append, piecewiseConsTrue c _ _ hc,
        piecewiseEndTrue inner post c w hc]
    · rw [piecewiseAndThenFalse c hc, List.nil_append, List.nil_append,
        piecewiseConsFalse c _ _ hc, piecewiseDropFalse _ post c w hc, piecewiseAllFalse]
  | cons b pre ih =>
    obtain ⟨k, x⟩ := b
    cases k with
    | none => rfl
    | some e => by_cases he : e <;> simp [choose, he, ih]

/-- An inner piecewise value in the otherwise branch is spliced in as is. -/
theorem piecewiseSpliceLast {α : Type} (pre inner : List (Option Prop × Option α)) :
    choose (pre ++ [(some True, choose inner)]) = choose (pre ++ inner) := by
  induction pre with
  | nil => simp [choose]
  | cons b pre ih =>
    obtain ⟨k, x⟩ := b
    cases k with
    | none => rfl
    | some e => by_cases he : e <;> simp [choose, he, ih]

/-- A lone otherwise branch is its value. -/
theorem piecewiseOtherwiseOnly {α : Type} (v : Option α) : choose [(some True, v)] = v := by
  simp [choose]

/-- The first condition is always asked: its guards float out. -/
theorem piecewiseFloatFirstGuard {α : Type} (g : Prop) (k : Option Prop) (v : Option α) (rest) :
    choose ((guardCondition g k, v) :: rest) = guardValue g (choose ((k, v) :: rest)) := by
  by_cases hg : g <;> simp [guardCondition, guardValue, hg, choose]

/-- A guard every branch value carries floats out: wherever the value is
    defined, some branch was chosen. -/
theorem piecewiseFloatCommonGuard {α : Type} (g : Prop) (branches : List (Option Prop × Option α)) :
    choose (branches.map (fun b => (b.1, guardValue g b.2))) = guardValue g (choose branches) := by
  induction branches with
  | nil => by_cases hg : g <;> simp [choose, guardValue, hg]
  | cons b rest ih =>
    obtain ⟨k, v⟩ := b
    cases k with
    | none => by_cases hg : g <;> simp [choose, guardValue, hg]
    | some c => by_cases hc : c <;> simp [choose, hc, ih]

/-- Facts of the whole: what every branch value has, the value has
    wherever it is defined. -/
theorem piecewiseFacts {α : Type} (p : α → Prop) (branches : List (Option Prop × Option α))
    (h : ∀ b ∈ branches, ∀ x, b.2 = some x → p x) :
    ∀ x, choose branches = some x → p x := by
  induction branches with
  | nil => simp [choose]
  | cons b rest ih =>
    obtain ⟨k, v⟩ := b
    intro x hx
    cases k with
    | none => simp [choose] at hx
    | some c =>
      by_cases hc : c
      · simp [choose, hc] at hx
        exact h _ List.mem_cons_self x hx
      · simp [choose, hc] at hx
        exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) x hx

/-- Substitution chooses a branch: at a point where the earlier conditions
    are false and this one holds, the value is this branch's. -/
theorem piecewiseChoose {α : Type} (pre post : List (Option Prop × Option α))
    (c : Prop) (v : Option α) (before : ∀ b ∈ pre, b.1 = some False) (h : c) :
    choose (pre ++ (some c, v) :: post) = v := by
  induction pre with
  | nil => simp [choose, h]
  | cons b pre ih =>
    obtain ⟨k, w⟩ := b
    have hk : k = some False := before _ List.mem_cons_self
    subst hk
    simpa [choose] using ih (fun b hb => before b (List.mem_cons_of_mem _ hb))

example := piecewiseOtherwiseOnly (some (1 : ℕ))
example := piecewiseMergeAdjacent ([] : List (Option Prop × Option ℕ)) [] True False (some 1)

/-- Pointwise branch arithmetic on two values with the same ordered tests.
    `f` is lifted strictly: a failed test or an undefined selected operand
    cannot expose a later branch in the result. -/
theorem piecewiseZipStrict {α β γ : Type} (f : α → β → γ)
    (branches : List (Option Prop × Option α × Option β)) :
    choose (branches.map fun (k, a, b) => (k, a.bind fun x => b.map (f x))) =
      (choose (branches.map fun (k, a, _) => (k, a))).bind fun x =>
        (choose (branches.map fun (k, _, b) => (k, b))).map (f x) := by
  induction branches with
  | nil => rfl
  | cons branch rest ih =>
    obtain ⟨k, a, b⟩ := branch
    cases k with
    | none => rfl
    | some c => by_cases hc : c <;> simp [choose, hc, ih]

end Verin.Rules
