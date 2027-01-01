module

public import Verin.Rules.Products

/-! A cast on the right supplies a witness of membership in that domain.
    Complex closure itself is witnessed by the type of each expression. -/
public section
namespace Verin.Rules

theorem naturalInteger (n : ℕ) : (n : ℂ) = ((n : ℤ) : ℂ) := (Int.cast_natCast n).symm
theorem rationalReal (q : ℚ) : (q : ℂ) = ((q : ℝ) : ℂ) := (Complex.ofReal_ratCast q).symm

theorem zeroNatural : (0 : ℂ) = ((0 : ℕ) : ℂ) := Nat.cast_zero.symm

theorem nonnegativeInteger (n : ℤ) (hn : 0 ≤ n) : (n : ℂ) = (n.toNat : ℂ) := by
  rw [naturalInteger, Int.toNat_of_nonneg hn]

theorem naturalAdd (x y : ℕ) : (x : ℂ) + y = ((x + y : ℕ) : ℂ) := (Nat.cast_add ..).symm
theorem naturalMultiply (x y : ℕ) : (x : ℂ) * y = ((x * y : ℕ) : ℂ) := (Nat.cast_mul ..).symm
theorem integerAdd (x y : ℤ) : (x : ℂ) + y = ((x + y : ℤ) : ℂ) := (Int.cast_add ..).symm
theorem integerMultiply (x y : ℤ) : (x : ℂ) * y = ((x * y : ℤ) : ℂ) := (Int.cast_mul ..).symm
theorem realAdd (x y : ℝ) : (x : ℂ) + y = ((x + y : ℝ) : ℂ) := (Complex.ofReal_add ..).symm
theorem realMultiply (x y : ℝ) : (x : ℂ) * y = ((x * y : ℝ) : ℂ) := (Complex.ofReal_mul ..).symm

theorem naturalPower (x n : ℕ) : (x : ℂ) ^ n = ((x ^ n : ℕ) : ℂ) := (Nat.cast_pow ..).symm
theorem integerPower (x : ℤ) (n : ℕ) : (x : ℂ) ^ n = ((x ^ n : ℤ) : ℂ) := (Int.cast_pow ..).symm

theorem rationalIntegerPower (x : ℚ) (n : ℤ) (_defined : PowerDefined x n) :
    (x : ℂ) ^ n = ((x ^ n : ℚ) : ℂ) := (Rat.cast_zpow ..).symm

theorem realIntegerPower (x : ℝ) (n : ℤ) (_defined : PowerDefined x n) :
    (x : ℂ) ^ n = ((x ^ n : ℝ) : ℂ) := (Complex.ofReal_zpow ..).symm

theorem naturalExponent (x : ℂ) (n : ℕ) : x ^ (n : ℂ) = x ^ n := Complex.cpow_natCast x n

theorem integerExponent (x : ℂ) (n : ℤ) (_defined : PowerDefined x n) :
    x ^ (n : ℂ) = x ^ n := Complex.cpow_intCast x n

/-- Which exact numbers are whole, and which are natural. -/
theorem numberMembership (q : ℚ) :
    ((∃ n : ℤ, (q : ℂ) = n) ↔ q.den = 1) ∧ ((∃ n : ℕ, (q : ℂ) = n) ↔ q.den = 1 ∧ 0 ≤ q) := by
  have whole (h : q.den = 1) : (q : ℂ) = (q.num : ℂ) :=
    (congrArg (fun r : ℚ => (r : ℂ)) ((Rat.den_eq_one_iff q).mp h).symm).trans
      (Rat.cast_intCast q.num)
  refine ⟨⟨?_, fun h => ⟨q.num, whole h⟩⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨n, e⟩
    have h : q = (n : ℚ) := by exact_mod_cast e
    rw [h, Rat.den_intCast]
  · rintro ⟨n, e⟩
    have h : q = (n : ℚ) := by exact_mod_cast e
    rw [h]
    exact ⟨Rat.den_natCast n, Nat.cast_nonneg n⟩
  · rintro ⟨h, nonnegative⟩
    exact ⟨q.num.toNat,
      (whole h).trans (nonnegativeInteger q.num (Rat.num_nonneg.mpr nonnegative))⟩

example := naturalInteger 3
example := rationalReal (2/3)
example := zeroNatural
example := nonnegativeInteger 2 (by decide)
example := naturalAdd 2 3
example := naturalMultiply 2 3
example := integerAdd (-2) 3
example := integerMultiply (-2) 3
example := realAdd Real.pi 1
example := realMultiply Real.pi 2
example := naturalPower 0 0
example := integerPower (-3) 2
example := rationalIntegerPower (1/3) (-2) (Or.inl (by norm_num))
example := realIntegerPower (-2) (-3) (Or.inl (by norm_num))
example := naturalExponent 0 0
example := integerExponent 2 (-1) (Or.inl (by norm_num))

end Verin.Rules
