module

public import Verin.Rules.Hyperbolic
public import Verin.Rules.ComplexParts
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! Rules `simplify` cites (see `docs/design/simplify.md`). Each holds for
    every complex value of its variables, or under the hypotheses stated
    (facts the engine proved before applying it). Orientation is the
    engine's: the left side is the part rewritten. Powers with exponent 2
    are monoid powers; the replay rewrites Verin's `x ^ (2 : ℂ)` to them
    first. The replay checks the domain of `tan` separately: `cos u ≠ 0`,
    the same as for `sin u * (cos u)⁻¹`. -/

public section
namespace Verin.Rules
open Complex (exp log sin cos sinh cosh I)

/- trig.matching -/

theorem simplifySinSquare (u : ℂ) : sin u ^ 2 = 1 - cos u ^ 2 := by
  rw [← Complex.sin_sq_add_cos_sq u]; ring

theorem simplifyCosSquare (u : ℂ) : cos u ^ 2 = 1 - sin u ^ 2 := by
  rw [← Complex.sin_sq_add_cos_sq u]; ring

theorem simplifySinSquareHalf (u : ℂ) : sin u ^ 2 = 1 / 2 - cos (2 * u) / 2 := by
  rw [Complex.cos_two_mul, ← Complex.sin_sq_add_cos_sq u]; ring

theorem simplifyCosSquareHalf (u : ℂ) : cos u ^ 2 = 1 / 2 + cos (2 * u) / 2 := by
  rw [Complex.cos_two_mul]; ring

theorem simplifySinhSquare (u : ℂ) : sinh u ^ 2 = cosh u ^ 2 - 1 := by
  rw [← Complex.cosh_sq_sub_sinh_sq u]; ring

theorem simplifyCoshSquare (u : ℂ) : cosh u ^ 2 = 1 + sinh u ^ 2 := by
  rw [← Complex.cosh_sq_sub_sinh_sq u]; ring

theorem simplifySinCos (u : ℂ) : 2 * cos u * sin u = sin (2 * u) := by
  rw [Complex.sin_two_mul]; ring

theorem simplifySinhCosh (u : ℂ) : 2 * cosh u * sinh u = sinh (2 * u) := by
  rw [Complex.sinh_two_mul]; ring

theorem simplifyTan (u : ℂ) : sin u * (cos u)⁻¹ = Complex.tan u := by
  rw [Complex.tan, div_eq_mul_inv]

/- powers.combine, powers.denest -/

theorem simplifyExpAdd (a b : ℂ) : exp a * exp b = exp (a + b) := (Complex.exp_add a b).symm

theorem simplifyMultiplyPower (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (a : ℂ) :
    (x : ℂ) ^ a * (y : ℂ) ^ a = ((x * y : ℝ) : ℂ) ^ a := by
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx hy]

theorem simplifyPowerPower (x : ℝ) (hx : 0 < x) (a : ℝ) (b : ℂ) :
    ((x : ℂ) ^ (a : ℂ)) ^ b = (x : ℂ) ^ ((a : ℂ) * b) := by
  rw [Complex.cpow_mul]
  · simp [← Complex.ofReal_log hx.le]
    exact Real.pi_pos
  · simp [← Complex.ofReal_log hx.le, Real.pi_pos.le]

theorem simplifySquareRootSquare (x : ℝ) : ((x : ℂ) ^ 2) ^ (1 / 2 : ℂ) = ((|x| : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow, ← sq_abs, Complex.ofReal_pow]
  rw [← Complex.cpow_natCast, ← Complex.cpow_mul]
  · norm_num
  · simp [← Complex.ofReal_log (abs_nonneg x)]; exact Real.pi_pos
  · simp [← Complex.ofReal_log (abs_nonneg x), Real.pi_pos.le]

/- logs -/

theorem simplifyLogAddPositive (x : ℝ) (hx : 0 < x) (y : ℂ) (hy : y ≠ 0) :
    log x + log y = log ((x : ℂ) * y) := by
  rw [Complex.log_ofReal_mul hx hy, Complex.ofReal_log hx.le]

theorem simplifyExpLog (x c : ℂ) (hx : x ≠ 0) : exp (c * log x) = x ^ c := by
  rw [Complex.cpow_def_of_ne_zero hx, mul_comm]

/- components -/

open ComplexConjugate in
theorem simplifyConjugateNorm (z : ℂ) :
    (z * conj z) ^ (1 / 2 : ℂ) = absValue z := by
  rw [Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_pow, simplifySquareRootSquare]
  simp [absValue, abs_of_nonneg (norm_nonneg z)]

/- radicals.denest -/

theorem simplifyRadicalPositiveSquare (z : ℝ) (hz : 0 ≤ z) :
    ((z : ℂ) ^ 2) ^ (1 / 2 : ℂ) = z := by
  rw [simplifySquareRootSquare, abs_of_nonneg hz]

theorem simplifyRadicalInverse (x y : ℂ) (h : x * y = 1) : x⁻¹ = y := by
  have hx : x ≠ 0 := by intro hx; simp [hx] at h
  calc x⁻¹ = x⁻¹ * (x * y) := by rw [h, mul_one]
       _ = y := by rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]

/- kronecker -/

open Classical in
@[expose] noncomputable def kroneckerDelta (a b : ℂ) : ℂ := if a = b then 1 else 0

open Classical in
theorem kroneckerEvaluate (a b : ℂ) : kroneckerDelta a b = if a = b then 1 else 0 := rfl

theorem kroneckerDiagonal (a : ℂ) : kroneckerDelta a a = 1 := by simp [kroneckerDelta]

theorem kroneckerPositivePower (a b : ℂ) (n : ℕ) (hn : n ≠ 0) :
    kroneckerDelta a b ^ n = kroneckerDelta a b := by
  by_cases h : a = b <;> simp [kroneckerDelta, h, hn]

end Verin.Rules
