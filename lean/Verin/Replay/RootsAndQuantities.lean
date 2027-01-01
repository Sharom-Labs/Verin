module

import Mathlib.Tactic.NormNum
import Verin.Rules.BinomialRoots
import Verin.Rules.FactorRoots
import Verin.Rules.Quantities

open Polynomial Verin.Rules

/-- `t^3 - 2`: the real root, then the pair, the lower member first. -/
example : (List.range 3).map (binomialPhase 3 0) = [0, 4, 2] := by decide

/-- `t^4 - 2`: both real roots, then the pair on the imaginary axis. -/
example : (List.range 4).map (binomialPhase 4 0) = [4, 0, 6, 2] := by decide

/-- `t^4 + 2` has no real root; the pair on the left comes first. -/
example : (List.range 4).map (binomialPhase 4 1) = [5, 3, 7, 1] := by decide

example := (binomialRootsInRadicals (a := 1) (b := -2) (n := 3) (by norm_num) (by norm_num)
  (by norm_num) _).mpr rfl

/-- A number in front of the only factor leaves every index alone. -/
example (f : ListedFactor) (once : f.multiplicity = 1) {zs ws : List ℂ}
    (hz : RootListing (C 3 * factorProduct [f]) zs) (hw : RootListing f.polynomial ws) (i : ℕ) :
    zs[i]? = ws[i]? := by
  have copies : (f.roots : Multiset ℂ) = factorRoots [f] := by
    rw [factorRoots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, once,
      one_nsmul]
  exact rootOfIrreducibleFactor three_ne_zero rfl copies f.listing.sorted f (k := i) rfl hz hw

/-- From 290 K to 300 K. -/
example : temperatureDifference ⟨300⟩ ⟨290⟩ = ⟨10⟩ :=
  TemperatureDifference.ext (by norm_num [temperatureDifference])
