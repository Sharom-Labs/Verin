module

public import Cedar.Rules.Domains
import Mathlib.Tactic.FieldSimp

public section
namespace Cedar.Rules

theorem exponentOne (x : ℂ) : x ^ (1 : ℂ) = x := Complex.cpow_one x
theorem exponentZero (x : ℂ) : x ^ (0 : ℂ) = 1 := Complex.cpow_zero x
theorem baseOne (a : ℂ) : (1 : ℂ) ^ a = 1 := Complex.one_cpow a

theorem baseZero (a : ℂ) (ha : 0 < a.re) : (0 : ℂ) ^ a = 0 := by
  apply Complex.zero_cpow
  intro h
  simp [h] at ha

theorem cancelInverse (x : ℂ) (hx : x ≠ 0) : x * x ^ (-1 : ℂ) = 1 := by
  rw [Complex.cpow_neg_one, mul_inv_cancel₀ hx]

theorem mergePowers (x a b : ℂ) (hx : x ≠ 0) : x ^ a * x ^ b = x ^ (a + b) :=
  (Complex.cpow_add a b hx).symm

theorem mergePositive (x a b : ℂ) (ha : 0 < a.re) (hb : 0 < b.re) :
    x ^ a * x ^ b = x ^ (a + b) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [baseZero a ha, baseZero b hb, baseZero (a+b) (by simpa using add_pos ha hb), zero_mul]
  · exact mergePowers x a b hx

theorem mergeFactor (x a : ℂ) (h : x ≠ 0 ∨ 0 < a.re) : x * x ^ a = x ^ (1 + a) := by
  rcases h with hx | ha
  · simpa using mergePowers x 1 a hx
  · simpa using mergePositive x 1 a (by simp) ha

/-- A surviving negative exponent already supplies the pole restriction. -/
theorem retainedPole (x a : ℂ) (ha : a.re < 0) : PowerDefined x a ↔ x ≠ 0 := by
  apply nonpositiveDomain x a ha.le
  intro h
  simp [h] at ha

theorem rationalPower (r : ℚ) (n : ℤ) (_hr : r ≠ 0) :
    (r : ℂ) ^ (n : ℂ) = ((r ^ n : ℚ) : ℂ) := by rw [Complex.cpow_intCast, Rat.cast_zpow]

theorem evenMinusOne (n : ℤ) (h : Even n) : (-1 : ℂ) ^ n = 1 := h.neg_one_zpow
theorem oddMinusOne (n : ℤ) (h : Odd n) : (-1 : ℂ) ^ n = -1 := h.neg_one_zpow

/-- An integer part splits off a power of -1: `(-1)^(n + f) = (-1)^n (-1)^f`,
    by `cpow_add` at the nonzero base -1 (principal branch throughout). -/
theorem minusOneShift (n : ℤ) (f : ℂ) :
    (-1 : ℂ) ^ ((n : ℂ) + f) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ f := by
  rw [Complex.cpow_add _ _ (by norm_num), Complex.cpow_intCast]

theorem evenShiftMinusOne (n : ℤ) (h : Even n) (f : ℂ) :
    (-1 : ℂ) ^ ((n : ℂ) + f) = (-1 : ℂ) ^ f := by
  rw [minusOneShift, h.neg_one_zpow, one_mul]

theorem oddShiftMinusOne (n : ℤ) (h : Odd n) (f : ℂ) :
    (-1 : ℂ) ^ ((n : ℂ) + f) = -(-1 : ℂ) ^ f := by
  rw [minusOneShift, h.neg_one_zpow, neg_one_mul]

/-- Powers of -1 have period 2 in the exponent. -/
theorem minusOnePeriod (a : ℂ) : (-1 : ℂ) ^ (a + 2) = (-1 : ℂ) ^ a := by
  have h := evenShiftMinusOne 2 (by decide) a
  rwa [add_comm, show ((2 : ℤ) : ℂ) = 2 by norm_num] at h

/-- Positive base and real inner exponent avoid winding, regardless of b. -/
theorem positiveTower (x a : ℝ) (b : ℂ) (hx : 0 < x) :
    ((x : ℂ) ^ (a : ℂ)) ^ b = (x : ℂ) ^ ((a : ℂ) * b) := by
  rw [Complex.cpow_mul_ofReal_nonneg hx.le, Complex.ofReal_cpow hx.le]

theorem rationalRoot (r s : ℚ) (p : ℤ) (q : ℕ) (hq : 1 < q) (hs : 0 < s) (hr : s ^ q = r) :
    (r : ℂ) ^ ((p : ℂ) / q) = ((s ^ p : ℚ) : ℂ) := by
  have hn : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have h := positiveTower (s : ℝ) q ((p : ℂ) / q) (Rat.cast_pos.mpr hs)
  rw [Complex.ofReal_ratCast, Complex.ofReal_natCast, Complex.cpow_natCast,
    mul_div_cancel₀ _ hn, Complex.cpow_intCast] at h
  rw [← hr, Rat.cast_pow, Rat.cast_zpow, h]

theorem squareRootSquare (t : ℝ) (ht : 0 ≤ t) :
    ((t : ℂ) ^ (2 : ℕ)) ^ (1/2 : ℂ) = (t : ℂ) := by
  have h := Complex.cpow_mul_ofReal_nonneg ht 2 (1 / 2)
  rw [Complex.ofReal_cpow ht, Complex.ofReal_ofNat, Complex.cpow_two] at h
  norm_num at h
  exact h.symm

example := exponentOne 0
example := exponentZero 0
example := baseOne Complex.I
example := baseZero (1 + Complex.I) (by simp)
example := cancelInverse 2 (by norm_num)
example := mergePowers 2 (-1) 2 (by norm_num)
example := mergePositive 0 1 2 (by simp) (by norm_num)
example := mergeFactor 0 1 (Or.inr (by simp))
example := retainedPole 2 (-1) (by simp)
example := rationalPower (2/3) (-2) (by norm_num)
example := evenMinusOne 4 (by decide)
example := oddMinusOne (-3) (by decide)
example := evenShiftMinusOne 2 (by decide) (1/3)
example := oddShiftMinusOne (-1) (by decide) (1/2)
example := minusOnePeriod (1/2)
example := positiveTower 2 (-1) Complex.I (by norm_num)
example := rationalRoot (8/27) (2/3) (-2) 3 (by decide) (by norm_num) (by norm_num)
example := squareRootSquare 0 (by simp)

end Cedar.Rules
