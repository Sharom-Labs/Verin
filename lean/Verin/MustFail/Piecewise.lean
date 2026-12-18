module

public import Verin.Rules.Piecewise

/-! Counterexamples to tempting rewrites of piecewise values: each wrong
    rule changes the value at some input. -/
public section
namespace Verin.MustFail
open Verin.Rules

/-- Branches do not commute: where both conditions hold, the first wins. -/
theorem piecewiseNoReorder :
    choose [(some True, some 1), (some True, some 2)] ≠
      choose [(some True, some (2 : ℕ)), (some True, some 1)] := by
  simp [choose]

/-- Equal values merge only when adjacent: `(v, c₁), (w, c₂), (v, c₃)` is
    not `(v, c₁ ∨ c₃), (w, c₂)` where `c₂` and `c₃` hold. -/
theorem piecewiseNoDistantMerge :
    choose [(some False, some 1), (some True, some 2), (some True, some 1)] ≠
      choose [(some (False ∨ True), some (1 : ℕ)), (some True, some 2)] := by
  simp [choose]

/-- A partial inner value (no otherwise branch) is not spliced into a
    middle branch: where its conditions fail, the whole is undefined, but
    spliced the next branch would apply. -/
theorem piecewiseNoPartialSplice :
    choose [(some True, choose [(some False, some 1)]), (some True, some (2 : ℕ))] ≠
      choose [(andThen True (some False), some 1), (some True, some 2)] := by
  simp [choose, andThen]

/-- A branch whose condition is undefined is not dropped: inputs reaching
    it are undefined. -/
theorem piecewiseNoDropUndefined :
    choose [(none, some 1), (some True, some (2 : ℕ))] ≠ choose [(some True, some 2)] := by
  simp [choose]

/-- Only the first condition's guards float out: a later one is asked
    only where the earlier conditions are false. -/
theorem piecewiseNoFloatLaterGuard :
    choose [(some True, some 1), (guardCondition False (some True), some (2 : ℕ))] ≠
      guardValue False (choose [(some True, some 1), (some True, some 2)]) := by
  simp [choose, guardValue]

/-- A guard only some values carry does not float out. -/
theorem piecewiseNoFloatPartialGuard :
    choose [(some False, guardValue False (some 1)), (some True, some (2 : ℕ))] ≠
      guardValue False (choose [(some False, some 1), (some True, some 2)]) := by
  simp [choose, guardValue]

end Verin.MustFail
