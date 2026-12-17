module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum

/-! Scalar certificate steps. An argument of type `ℂ` denotes an already
    evaluated value; `Domains` handles erasing an unevaluated subtree. -/
public section
namespace Cedar.Rules

theorem addFlatten (x y z : ℂ) : (x + y) + z = x + (y + z) := add_assoc ..
theorem multiplyFlatten (x y z : ℂ) : (x * y) * z = x * (y * z) := mul_assoc ..
theorem addSwap (x y : ℂ) : x + y = y + x := add_comm ..
theorem multiplySwap (x y : ℂ) : x * y = y * x := mul_comm ..
theorem removeZero (x : ℂ) : x + 0 = x := add_zero x
theorem removeOne (x : ℂ) : x * 1 = x := mul_one x
theorem emptySum : ([] : List ℂ).sum = 0 := rfl
theorem emptyProduct : ([] : List ℂ).prod = 1 := rfl
theorem singletonSum (x : ℂ) : [x].sum = x := List.sum_singleton
theorem singletonProduct (x : ℂ) : [x].prod = x := List.prod_singleton

theorem rationalAdd (c d : ℚ) : (c : ℂ) + d = ((c + d : ℚ) : ℂ) := (Rat.cast_add ..).symm
theorem rationalMultiply (c d : ℚ) : (c : ℂ) * d = ((c * d : ℚ) : ℂ) := (Rat.cast_mul ..).symm
theorem rationalInteger (n : ℤ) : ((n : ℚ) : ℂ) = n := Rat.cast_intCast n

theorem collectTerms (c d : ℚ) (t : ℂ) :
    (c : ℂ) * t + (d : ℂ) * t = ((c + d : ℚ) : ℂ) * t := by rw [Rat.cast_add, add_mul]

theorem implicitCoefficient (t : ℂ) : t = 1 * t := (one_mul t).symm
theorem zeroProduct (t : ℂ) : 0 * t = 0 := zero_mul t
theorem squareFactor (x : ℂ) : x * x = x ^ (2 : ℕ) := (pow_two x).symm
theorem keep (x : ℂ) : x = x := rfl
theorem holdValue (x : ℂ) : id x = x := rfl

example := addFlatten 1 2 3
example := multiplyFlatten 1 2 3
example := addSwap 1 2
example := multiplySwap 1 2
example := removeZero 1
example := removeOne 2
example := emptySum
example := emptyProduct
example := singletonSum 3
example := singletonProduct 3
example := rationalAdd (1/2) (2/3)
example := rationalMultiply (1/2) (2/3)
example := rationalInteger (-3)
example := collectTerms 2 3 Complex.I
example := implicitCoefficient 2
example := zeroProduct 2
example := squareFactor Complex.I
example := keep Complex.I
example := holdValue Complex.I

end Cedar.Rules
