module
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.TypeStar
public import Std.Sat.CNF.Sat
public import Std.Tactic.BVDecide.LRAT.Checker

/-! Unsatisfiability by clauses that unit propagation derives, with the
clauses to use in order (the RUP part of the LRAT format; Cruz-Filipe, Heule,
Hunt, Kaufmann, and Schneider-Kamp, Efficient certified RAT verification,
CADE 2017).

Lean core has a checker for all of LRAT, proven sound, that is made for
compiled code: arrays, and recursion that the kernel unfolds badly. The one
here is made for `decide +kernel`: a binary tree instead of an array, and
recursion on lists. It has no RAT steps, which keep satisfiability but don't
follow from the clauses. `unsatisfiable_of_core` takes core's checker as the
certificate instead. Both conclude the same statement. -/
@[expose] public section
namespace Verin.Certificates.Satisfiability

/-! ### A finite map from numbers -/

inductive Tree (α : Type*) where
  | leaf
  | node (value : Option α) (odd even : Tree α)

namespace Tree
variable {α : Type*}

/-- The root has the key 0; the keys `2 n + 1` are on one side, and `2 n + 2` on the other. -/
def find : Tree α → ℕ → Option α
  | leaf, _ => none
  | node value odd even, n =>
    if Nat.beq n 0 = true then value
    else if Nat.beq (n % 2) 1 = true then find odd (n / 2)
    else find even (n / 2 - 1)

/-- Keys too large for the `fuel` are left out, which loses a clause or an
assignment and can only make a check fail. -/
def store (value : Option α) : ℕ → Tree α → ℕ → Tree α
  | 0, t, _ => t
  | fuel + 1, leaf, n =>
    if Nat.beq n 0 = true then node value leaf leaf
    else if Nat.beq (n % 2) 1 = true then node none (store value fuel leaf (n / 2)) leaf
    else node none leaf (store value fuel leaf (n / 2 - 1))
  | fuel + 1, node old odd even, n =>
    if Nat.beq n 0 = true then node value odd even
    else if Nat.beq (n % 2) 1 = true then node old (store value fuel odd (n / 2)) even
    else node old odd (store value fuel even (n / 2 - 1))

theorem find_leaf (n : ℕ) : (leaf : Tree α).find n = none := by simp only [find]

/-- What is found after an insertion is the new value at its key, or it was
there before. -/
theorem find_store (value : Option α) (w : α) : ∀ (fuel : ℕ) (t : Tree α) (i j : ℕ),
    (store value fuel t i).find j = some w → (value = some w ∧ i = j) ∨ t.find j = some w
  | 0, t, i, j, h => .inr h
  | fuel + 1, t, i, j, h => by
    -- The children of the tree; those of a leaf are leaves.
    have children : ∃ (old : Option α) (odd even : Tree α),
        (∀ j, t.find j = (node old odd even).find j) ∧
        store value (fuel + 1) t i =
          if Nat.beq i 0 = true then node value odd even
          else if Nat.beq (i % 2) 1 = true then node old (store value fuel odd (i / 2)) even
          else node old odd (store value fuel even (i / 2 - 1)) := by
      cases t with
      | leaf =>
        refine ⟨none, leaf, leaf, fun j => ?_, rfl⟩
        simp only [find, ite_self]
      | node old odd even => exact ⟨old, odd, even, fun j => rfl, rfl⟩
    obtain ⟨old, odd, even, same, inserted⟩ := children
    rw [inserted] at h
    rw [same]
    have zero : ∀ n, Nat.beq n 0 = true ↔ n = 0 := fun n =>
      ⟨Nat.eq_of_beq_eq_true, by rintro rfl; rfl⟩
    have one : ∀ n, Nat.beq n 1 = true ↔ n = 1 := fun n =>
      ⟨Nat.eq_of_beq_eq_true, by rintro rfl; rfl⟩
    simp only [zero, one] at h
    by_cases i0 : i = 0
    · simp only [i0, ↓reduceIte, find, zero, one] at h
      simp only [find, zero, one]
      by_cases j0 : j = 0
      · simp only [j0, ↓reduceIte] at h
        exact .inl ⟨h, i0.trans j0.symm⟩
      · simp only [j0, ↓reduceIte] at h ⊢
        exact .inr h
    · by_cases i1 : i % 2 = 1
      · simp only [i0, i1, ↓reduceIte, find, zero, one] at h
        simp only [find, zero, one]
        by_cases j0 : j = 0
        · simp only [j0, ↓reduceIte] at h ⊢
          exact .inr h
        · by_cases j1 : j % 2 = 1
          · simp only [j0, j1, ↓reduceIte] at h ⊢
            rcases find_store value w fuel odd (i / 2) (j / 2) h with ⟨new, equal⟩ | before
            · exact .inl ⟨new, by omega⟩
            · exact .inr before
          · simp only [j0, j1, ↓reduceIte] at h ⊢
            exact .inr h
      · simp only [i0, i1, ↓reduceIte, find, zero, one] at h
        simp only [find, zero, one]
        by_cases j0 : j = 0
        · simp only [j0, ↓reduceIte] at h ⊢
          exact .inr h
        · by_cases j1 : j % 2 = 1
          · simp only [j0, j1, ↓reduceIte] at h ⊢
            exact .inr h
          · simp only [j0, j1, ↓reduceIte] at h ⊢
            rcases find_store value w fuel even (i / 2 - 1) (j / 2 - 1) h with
              ⟨new, equal⟩ | before
            · exact .inl ⟨new, by omega⟩
            · exact .inr before

/-- Enough for keys below `2 ^ 64`. -/
def put (t : Tree α) (n : ℕ) (value : α) : Tree α := store (some value) 64 t n
def remove (t : Tree α) (n : ℕ) : Tree α := store none 64 t n

theorem find_put {t : Tree α} {i j : ℕ} {value w : α} (h : (t.put i value).find j = some w) :
    (value = w ∧ i = j) ∨ t.find j = some w := by
  rcases find_store _ _ _ _ _ _ h with ⟨new, equal⟩ | before
  · exact .inl ⟨Option.some.inj new, equal⟩
  · exact .inr before

theorem find_remove {t : Tree α} {i j : ℕ} {w : α} (h : (t.remove i).find j = some w) :
    t.find j = some w := by
  rcases find_store _ _ _ _ _ _ h with ⟨new, _⟩ | before
  · exact absurd new.symm (Option.some_ne_none w)
  · exact before
end Tree

/-! ### The checker -/

/-- A variable, and the value that makes the literal true. -/
abbrev Literal := ℕ × Bool
abbrev Clause := List Literal

def Satisfies (a : ℕ → Bool) (c : Clause) : Prop := ∃ l ∈ c, a l.1 = l.2

/-- No assignment satisfies all clauses. -/
def Unsatisfiable (clauses : List Clause) : Prop := ∀ a, ¬ ∀ c ∈ clauses, Satisfies a c

inductive Step where
  /-- A derived clause under a new number, and the clauses that show it. -/
  | add (number : ℕ) (clause : Clause) (hints : List ℕ)
  | delete (numbers : List ℕ)

inductive Propagation where
  | conflict
  | unit (l : Literal)
  | stuck

def allFalse (values : Tree Bool) : Clause → Bool
  | [] => true
  | (i, b) :: c =>
    match values.find i with
    | some d => !(d == b) && allFalse values c
    | none => false

/-- What a clause gives under a partial assignment. -/
def propagate (values : Tree Bool) : Clause → Propagation
  | [] => .conflict
  | (i, b) :: c =>
    match values.find i with
    | some d => if (d == b) = true then .stuck else propagate values c
    | none => if allFalse values c = true then .unit (i, b) else .stuck

/-- Whether the hints lead to a conflict. -/
def refutes (clauses : Tree Clause) : Tree Bool → List ℕ → Bool
  | _, [] => false
  | values, hint :: hints =>
    match clauses.find hint with
    | none => false
    | some c =>
      match propagate values c with
      | .conflict => true
      | .unit (i, b) => refutes clauses (values.put i b) hints
      | .stuck => false

def falsify : Clause → Tree Bool
  | [] => .leaf
  | (i, b) :: c => (falsify c).put i (!b)

def removeAll (clauses : Tree Clause) : List ℕ → Tree Clause
  | [] => clauses
  | n :: numbers => removeAll (clauses.remove n) numbers

def checkSteps (clauses : Tree Clause) : List Step → Bool
  | [] => false
  | .add number clause hints :: steps =>
    refutes clauses (falsify clause) hints &&
      (clause.isEmpty || checkSteps (clauses.put number clause) steps)
  | .delete numbers :: steps => checkSteps (removeAll clauses numbers) steps

/-- The clauses of the formula have the numbers `n + 1`, `n + 2`, and so on. -/
def number (n : ℕ) : List Clause → Tree Clause
  | [] => .leaf
  | c :: clauses => (number (n + 1) clauses).put (n + 1) c

def checkUnsatisfiable (clauses : List Clause) (steps : List Step) : Bool :=
  checkSteps (number 0 clauses) steps

/-! ### Soundness -/

section
variable {a : ℕ → Bool}

def Agrees (a : ℕ → Bool) (values : Tree Bool) : Prop := ∀ i b, values.find i = some b → a i = b

def AllHold (a : ℕ → Bool) (clauses : Tree Clause) : Prop :=
  ∀ n c, clauses.find n = some c → Satisfies a c

theorem satisfies_cons {l : Literal} {c : Clause} (h : Satisfies a (l :: c)) :
    a l.1 = l.2 ∨ Satisfies a c := by
  obtain ⟨m, mem, holds⟩ := h
  rcases List.mem_cons.mp mem with rfl | inside
  · exact .inl holds
  · exact .inr ⟨m, inside, holds⟩

theorem not_satisfies_nil : ¬Satisfies a [] := fun ⟨_, mem, _⟩ => List.not_mem_nil mem

theorem allFalse_sound {values : Tree Bool} (agrees : Agrees a values) : ∀ c : Clause,
    allFalse values c = true → ¬Satisfies a c
  | [], _, h => not_satisfies_nil h
  | (i, b) :: c, h, holds => by
    simp only [allFalse] at h
    split at h
    · rename_i d found
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
      rcases satisfies_cons holds with first | rest
      · exact h.1 ((agrees i d found).symm.trans first)
      · exact allFalse_sound agrees c h.2 rest
    · exact Bool.false_ne_true h

/-- What the result of a propagation says about an assignment. -/
def Gives (a : ℕ → Bool) : Propagation → Prop
  | .conflict => False
  | .unit l => a l.1 = l.2
  | .stuck => True

theorem propagate_sound {values : Tree Bool} (agrees : Agrees a values) : ∀ c : Clause,
    Satisfies a c → Gives a (propagate values c)
  | [], h => absurd h not_satisfies_nil
  | (i, b) :: c, h => by
    rw [propagate]
    split
    · rename_i d found
      split
      · trivial
      · rename_i different
        rcases satisfies_cons h with first | rest
        · exact absurd (beq_iff_eq.mpr ((agrees i d found).symm.trans first)) different
        · exact propagate_sound agrees c rest
    · split
      · rename_i others
        rcases satisfies_cons h with first | rest
        · exact first
        · exact absurd rest (allFalse_sound agrees c others)
      · trivial

theorem agrees_put {values : Tree Bool} (agrees : Agrees a values) {i : ℕ} {b : Bool}
    (holds : a i = b) : Agrees a (values.put i b) := by
  intro j d found
  rcases Tree.find_put found with ⟨equal, same⟩ | before
  · rw [← same, ← equal]
    exact holds
  · exact agrees j d before

theorem refutes_sound {clauses : Tree Clause} (all : AllHold a clauses) :
    ∀ (hints : List ℕ) (values : Tree Bool), Agrees a values →
      refutes clauses values hints = true → False
  | [], _, _, h => Bool.false_ne_true h
  | hint :: hints, values, agrees, h => by
    simp only [refutes] at h
    split at h
    · exact Bool.false_ne_true h
    · rename_i c found
      have sound := propagate_sound agrees c (all hint c found)
      split at h
      · rename_i conflict
        rw [conflict] at sound
        exact sound
      · rename_i i b derived
        rw [derived] at sound
        exact refutes_sound all hints _ (agrees_put agrees sound) h
      · exact Bool.false_ne_true h

theorem agrees_falsify : ∀ c : Clause, ¬Satisfies a c → Agrees a (falsify c)
  | [], _ => by
    intro i b found
    exact absurd (found.symm.trans (Tree.find_leaf i)) (Option.some_ne_none b)
  | (i, b) :: c, h => by
    refine agrees_put (agrees_falsify c fun ⟨l, mem, holds⟩ =>
      h ⟨l, List.mem_cons_of_mem _ mem, holds⟩) ?_
    have other : a i ≠ b := fun holds => h ⟨(i, b), List.mem_cons_self, holds⟩
    exact Bool.eq_not_of_ne other

theorem allHold_put {clauses : Tree Clause} (all : AllHold a clauses) {n : ℕ} {c : Clause}
    (holds : Satisfies a c) : AllHold a (clauses.put n c) := by
  intro m d found
  rcases Tree.find_put found with ⟨equal, _⟩ | before
  · rw [← equal]
    exact holds
  · exact all m d before

theorem allHold_removeAll : ∀ (numbers : List ℕ) (clauses : Tree Clause), AllHold a clauses →
    AllHold a (removeAll clauses numbers)
  | [], _, all => all
  | n :: numbers, clauses, all =>
    allHold_removeAll numbers (clauses.remove n) fun m c found =>
      all m c (Tree.find_remove found)

theorem checkSteps_sound : ∀ (steps : List Step) (clauses : Tree Clause), AllHold a clauses →
    checkSteps clauses steps = true → False
  | [], _, _, h => Bool.false_ne_true h
  | .add n c hints :: steps, clauses, all, h => by
    simp only [checkSteps, Bool.and_eq_true, Bool.or_eq_true] at h
    have holds : Satisfies a c := by
      by_contra fails
      exact refutes_sound all hints _ (agrees_falsify c fails) h.1
    rcases h.2 with empty | more
    · rw [List.isEmpty_iff.mp empty] at holds
      exact not_satisfies_nil holds
    · exact checkSteps_sound steps _ (allHold_put all holds) more
  | .delete numbers :: steps, clauses, all, h => by
    simp only [checkSteps] at h
    exact checkSteps_sound steps _ (allHold_removeAll numbers clauses all) h

theorem allHold_number : ∀ (clauses : List Clause) (n : ℕ), (∀ c ∈ clauses, Satisfies a c) →
    AllHold a (number n clauses)
  | [], n, _ => by
    intro m c found
    exact absurd (found.symm.trans (Tree.find_leaf m)) (Option.some_ne_none c)
  | c :: clauses, n, h =>
    allHold_put (allHold_number clauses (n + 1) fun d mem => h d (List.mem_cons_of_mem _ mem))
      (h c List.mem_cons_self)
end

/-- **No assignment satisfies the clauses.** -/
theorem unsatisfiable {clauses : List Clause} {steps : List Step}
    (h : checkUnsatisfiable clauses steps = true) : Unsatisfiable clauses := fun _ all =>
  checkSteps_sound steps _ (allHold_number clauses 0 all) h

/-- A formula entails a clause, when it and the negated literals are refuted. -/
theorem entails {clauses : List Clause} {c : Clause} {steps : List Step}
    (h : checkUnsatisfiable (c.map (fun l => [(l.1, !l.2)]) ++ clauses) steps = true)
    {a : ℕ → Bool} (all : ∀ d ∈ clauses, Satisfies a d) : Satisfies a c := by
  by_contra fails
  refine unsatisfiable h a fun d mem => ?_
  rcases List.mem_append.mp mem with negated | inside
  · obtain ⟨l, inClause, rfl⟩ := List.mem_map.mp negated
    have other : a l.1 ≠ l.2 := fun holds => fails ⟨l, inClause, holds⟩
    exact ⟨(l.1, !l.2), List.mem_cons_self, Bool.eq_not_of_ne other⟩
  · exact all d inside

/-! ### The formulas of Lean core -/

open Std.Sat in
def formula : List Clause → CNF ℕ
  | [] => .empty
  | c :: clauses => (formula clauses).add (.ofLiterals c)

open Std.Sat in
theorem sat_formula {a : ℕ → Bool} : ∀ clauses : List Clause,
    CNF.Sat a (formula clauses) ↔ ∀ c ∈ clauses, Satisfies a c
  | [] => by
    simp only [formula, CNF.sat_empty, true_iff]
    exact fun c mem => absurd mem List.not_mem_nil
  | c :: clauses => by
    rw [formula, CNF.sat_add, sat_formula clauses, List.forall_mem_cons]
    have one : CNF.Clause.Sat a (.ofLiterals c) ↔ Satisfies a c := by
      simp only [CNF.Clause.sat_iff_exists_mem_eq, ← CNF.Clause.mem_literals_iff,
        CNF.Clause.literals_ofLiterals, Satisfies]
    rw [one]

open Std.Sat in
/-- Unsatisfiable here is `Unsat` in core. -/
theorem unsat_formula (clauses : List Clause) :
    (formula clauses).Unsat ↔ Unsatisfiable clauses := by
  rw [CNF.unsat_iff_not_sat]
  exact forall_congr' fun a => not_congr (sat_formula clauses)

open Std.Tactic.BVDecide in
/-- The same conclusion from core's checker of LRAT, RAT steps included. -/
theorem unsatisfiable_of_core {clauses : List Clause} {certificate : Array LRAT.IntAction}
    (h : LRAT.check certificate (formula clauses) = true) : Unsatisfiable clauses :=
  (unsat_formula clauses).mp (LRAT.check_sound certificate _ h)
end Verin.Certificates.Satisfiability
