module

public import Verin.Rules.Hyperbolic
public import Verin.Rules.ComplexParts
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Bessel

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

/- rational -/

theorem simplifyScalarDistribute (a x y : ℂ) : a * (x + y) = a * x + a * y := mul_add a x y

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

theorem simplifyTanSquare (u : ℂ) (h : cos u ≠ 0) :
    Complex.tan u ^ 2 + 1 = (cos u ^ 2)⁻¹ := by
  rw [Complex.tan]
  field_simp
  linear_combination Complex.sin_sq_add_cos_sq u

/- powers.combine, powers.denest -/

theorem simplifyExpAdd (a b : ℂ) : exp a * exp b = exp (a + b) := (Complex.exp_add a b).symm

theorem simplifyExpFactorSum (a p : ℂ) (xs : List ℂ) :
    (xs.map fun x => exp (a + x)).sum =
      exp (a + p) * (xs.map fun x => exp (x - p)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add, ← Complex.exp_add]; ring_nf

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

theorem simplifyLogSubPositive (p : ℝ) (hp : 0 < p) (z : ℂ) (hz : z ≠ 0) :
    log z - log p = log (z / (p : ℂ)) := by
  have hp' : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have h := simplifyLogAddPositive p hp (z / (p : ℂ)) (div_ne_zero hz hp')
  rw [show (p : ℂ) * (z / (p : ℂ)) = z by field_simp] at h
  linear_combination -h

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

theorem simplifyRadicalFactorPairs (r d : ℝ) (hd : d ≠ 0) (xs : List ℝ) :
    ((↑((xs.map fun x => x + r * x).sum)) : ℂ) ^ (1 / 2 : ℂ) =
      ((↑((d + d * r) * (xs.map fun x => x / d).sum)) : ℂ) ^ (1 / 2 : ℂ) := by
  suffices h : (xs.map fun x => x + r * x).sum = (d + d * r) * (xs.map fun x => x / d).sum by rw [h]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, mul_add]
    field_simp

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

theorem kroneckerNatural (a b : ℂ) : ∃ n : ℕ, kroneckerDelta a b = n := by
  by_cases h : a = b
  · exact ⟨1, by rw [kroneckerDelta, ite_eq_left h, Nat.cast_one]⟩
  · exact ⟨0, by rw [kroneckerDelta, ite_eq_right h, Nat.cast_zero]⟩

theorem kroneckerPositivePower (a b : ℂ) (n : ℕ) (hn : n ≠ 0) :
    kroneckerDelta a b ^ n = kroneckerDelta a b := by
  by_cases h : a = b <;> simp [kroneckerDelta, h, hn]

/- Gamma. The engine excludes poles before using these identities. -/

theorem gammaNatural (n : ℕ) : Complex.Gamma (n + 1) = n.factorial :=
  Complex.Gamma_nat_eq_factorial n

theorem gammaPositive (x : ℝ) (hx : 0 < x) : ∃ r : ℝ, Complex.Gamma x = r ∧ 0 < r :=
  ⟨Real.Gamma x, Complex.Gamma_ofReal x, Real.Gamma_pos_of_pos hx⟩

/-- Gamma with its poles, the numbers 0, -1, -2, and so on, left out.
    Mathlib gives it the value 0 there. -/
@[expose] noncomputable def gammaValue (z : ℂ) : Option ℂ := by
  classical
  exact if ∃ n : ℕ, z = -(n : ℂ) then none else some (Complex.Gamma z)

theorem gammaDomain (z : ℂ) : (gammaValue z).isSome ↔ ¬ ∃ n : ℕ, z = -(n : ℂ) := by
  classical
  by_cases h : ∃ n : ℕ, z = -(n : ℂ)
  · have e : gammaValue z = none := ite_eq_left h
    rw [e]
    exact iff_of_false Bool.false_ne_true (not_not_intro h)
  · have e : gammaValue z = some (Complex.Gamma z) := ite_eq_right h
    rw [e]
    exact iff_of_true rfl h

/-- A positive number is no pole. -/
theorem gammaPositiveDomain (x : ℝ) (hx : 0 < x) : (gammaValue x).isSome := by
  refine (gammaDomain x).mpr ?_
  rintro ⟨n, e⟩
  have real : x = -(n : ℝ) := by exact_mod_cast e
  exact absurd hx (not_lt.mpr (real.le.trans (neg_nonpos.mpr n.cast_nonneg)))

theorem gammaHalfNatural (n : ℕ) :
    Complex.Gamma (n + 1 / 2) = ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) *
      ∏ k ∈ Finset.range n, ((k : ℂ) + 1 / 2) := by
  induction n with
  | zero => simpa using Complex.Gamma_one_half_eq
  | succ n ih =>
    have hn : (n : ℂ) + 1 / 2 ≠ 0 := by
      simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat] using
        (Complex.ofReal_ne_zero.mpr (show (n : ℝ) + 1 / 2 ≠ 0 by positivity))
    rw [Nat.cast_succ, add_right_comm, Complex.Gamma_add_one _ hn, ih, Finset.prod_range_succ]
    ring

theorem gammaHalfNegative (n : ℕ) :
    Complex.Gamma (1 / 2 - n) = ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) /
      ∏ k ∈ Finset.range n, (-(k : ℂ) - 1 / 2) := by
  induction n with
  | zero => simpa using Complex.Gamma_one_half_eq
  | succ n ih =>
    have hn : (-(n : ℂ) - 1 / 2) ≠ 0 := by
      intro h
      have hr := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re, Complex.zero_re] at hr
      have hh : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num [Complex.div_re]
      rw [hh] at hr
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hstep := Complex.Gamma_add_one (-(n : ℂ) - 1 / 2) hn
    rw [show -(n : ℂ) - 1 / 2 + 1 = 1 / 2 - n by ring, ih] at hstep
    rw [Nat.cast_succ, show 1 / 2 - ((n : ℂ) + 1) = -(n : ℂ) - 1 / 2 by ring,
      Finset.prod_range_succ, ← div_div, hstep, mul_div_cancel_left₀ _ hn]

theorem simplifyGammaRatio (z : ℝ) (hz : 0 < z) :
    Complex.Gamma ((z : ℂ) + 1) / Complex.Gamma z = z := by
  rw [Complex.Gamma_add_one _ (by exact_mod_cast hz.ne'), mul_div_cancel_right₀ _
    (Complex.Gamma_ne_zero_of_re_pos (by simpa using hz))]

/-- The denominator being off its poles also excludes every numerator pole. -/
theorem simplifyGammaRatioOffPoles (z : ℂ) (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
    (∀ n : ℕ, z + 1 ≠ -(n : ℂ)) ∧ Complex.Gamma (z + 1) / Complex.Gamma z = z := by
  constructor
  · intro n h
    apply hz (n + 1)
    push_cast
    linear_combination h
  · rw [Complex.Gamma_add_one _ (by simpa using hz 0), mul_div_cancel_right₀ _
      (Complex.Gamma_ne_zero hz)]

theorem simplifyFactorialOverArgument (n : ℕ) (hn : n ≠ 0) :
    (n.factorial : ℂ) / (n : ℂ) = Complex.Gamma n := by
  rw [← gammaNatural, Complex.Gamma_add_one _ (Nat.cast_ne_zero.mpr hn)]
  field_simp

theorem simplifyFactorialOverGamma (n : ℕ) (hn : n ≠ 0) :
    (n.factorial : ℂ) / Complex.Gamma n = (n : ℂ) := by
  rw [← gammaNatural, Complex.Gamma_add_one _ (Nat.cast_ne_zero.mpr hn),
    mul_div_cancel_right₀ _ (Complex.Gamma_ne_zero_of_re_pos (by simpa using Nat.pos_of_ne_zero hn))]

theorem simplifyGammaReflection (z : ℝ) (_h0 : 0 < z) (_h1 : z < 1) :
    Complex.Gamma z * Complex.Gamma (1 - (z : ℂ)) = (Real.pi : ℂ) / sin ((Real.pi : ℂ) * z) :=
  Complex.Gamma_mul_Gamma_one_sub z

theorem simplifyGammaDuplication (z : ℝ) (_h : 0 < z) :
    Complex.Gamma (2 * (z : ℂ)) * (2 : ℂ) ^ (1 - 2 * (z : ℂ)) * ↑(√Real.pi) =
      Complex.Gamma z * Complex.Gamma ((z : ℂ) + 1 / 2) :=
  (Complex.Gamma_mul_Gamma_add_half z).symm

/- Bessel J: integer orders avoid a cut in the argument. -/

open Classical in
theorem besselJAtZero (n : ℤ) : Complex.besselJ n 0 = if n = 0 then 1 else 0 := by
  rw [Complex.besselJ_zero]
  simp

theorem besselJNegativeOrder (n : ℤ) (x : ℂ) :
    Complex.besselJ (-(n : ℂ)) x = (-1 : ℂ) ^ n * Complex.besselJ n x := by
  exact Complex.besselJ_neg_int n x

theorem besselJNegativeArgument (n : ℤ) (x : ℂ) :
    Complex.besselJ n (-x) = (-1 : ℂ) ^ n * Complex.besselJ n x :=
  Complex.besselJ_int_neg n x

theorem besselJScaledOrders (n x : ℂ) :
    x * Complex.besselJ (n - 1) x + x * Complex.besselJ (n + 1) x =
      2 * n * Complex.besselJ n x :=
  (Complex.two_mul_self_mul_besselJ n x).symm

theorem besselJAdjacentOrders (n x : ℂ) (hx : x ≠ 0) :
    Complex.besselJ (n - 1) x + Complex.besselJ (n + 1) x =
      (2 * n * Complex.besselJ n x) / x := by
  rw [eq_div_iff hx, mul_comm _ x, mul_add, ← Complex.two_mul_self_mul_besselJ]

end Verin.Rules
