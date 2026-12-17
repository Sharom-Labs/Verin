module

public import Cedar.Rules.Facts
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Elementary functions: `exp`, `log`, `sin`, `cos`, `tan`, and the
    constants `pi`, `E`, `I`. Cedar's `pi` is `(Real.pi : ℂ)`, `E` is
    `(Real.exp 1 : ℂ)`, and `I` is the power `(-1) ^ (1/2)`, which equals
    Mathlib's `Complex.I`. `exp`, `sin`, and `cos` are total. `log` is
    Mathlib's principal `Complex.log` (`-π < arg ≤ π`) but undefined at zero,
    where Mathlib's `log 0 = 0` is a junk value; `tan` is `sin / cos`,
    undefined where `cos` vanishes, where Mathlib's `tan` is junk. As in
    `Domains`, `none` denotes an undefined term. -/
public section
namespace Cedar.Rules
open Complex (exp log sin cos I)
open Real (pi)

@[expose] def LogDefined (x : ℂ) : Prop := x ≠ 0

@[expose] noncomputable def logValue (x : ℂ) : Option ℂ := by
  classical
  exact if LogDefined x then some (log x) else none

@[expose] def TanDefined (x : ℂ) : Prop := cos x ≠ 0

@[expose] noncomputable def tanValue (x : ℂ) : Option ℂ := by
  classical
  exact if TanDefined x then some (sin x / cos x) else none

/- Definedness. -/

theorem logDomain (x : ℂ) : (logValue x).isSome ↔ x ≠ 0 := by
  classical
  by_cases h : x = 0 <;> simp [logValue, LogDefined, h]

theorem logAt (x : ℂ) (hx : x ≠ 0) : logValue x = some (log x) := by
  simp [logValue, LogDefined, hx]

theorem rejectLogZero : logValue 0 = none := by simp [logValue, LogDefined]

theorem tanDomain (x : ℂ) : (tanValue x).isSome ↔ cos x ≠ 0 := by
  classical
  by_cases h : cos x = 0 <;> simp [tanValue, TanDefined, h]

theorem tanAt (x : ℂ) (hx : cos x ≠ 0) : tanValue x = some (sin x / cos x) := by
  simp [tanValue, TanDefined, hx]

/- Constants. -/

theorem imaginaryUnit : (-1 : ℂ) ^ (1/2 : ℂ) = I := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
  rw [show (pi : ℂ) * I * (1/2 : ℂ) = (pi / 2 : ℝ) * I by push_cast; ring]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- A real power of -1 is a point on the unit circle at angle `π x`. -/
theorem minusOneAngle (x : ℝ) : (-1 : ℂ) ^ (x : ℂ) = exp ((pi * x : ℝ) * I) := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
  push_cast
  ring_nf

/-- The canonical forms `(-1)^f` and `-(-1)^f` with `0 ≤ f < 1` are unique:
    distinct exponents give distinct values, and no `(-1)^f` equals a
    `-(-1)^g`. With `f = 0` this covers the numbers `1` and `-1`. -/
theorem minusOneCanonical (f g : ℝ) (hf : 0 ≤ f ∧ f < 1) (hg : 0 ≤ g ∧ g < 1) :
    ((-1 : ℂ) ^ (f : ℂ) = (-1 : ℂ) ^ (g : ℂ) → f = g) ∧
      (-1 : ℂ) ^ (f : ℂ) ≠ -(-1 : ℂ) ^ (g : ℂ) := by
  rw [minusOneAngle, minusOneAngle]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    have angle : ((pi * f : ℝ) : ℂ) = ((pi * (g + 2 * n) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      push_cast at hn ⊢
      linear_combination hn
    have e : f = g + 2 * n :=
      mul_left_cancel₀ Real.pi_ne_zero (Complex.ofReal_injective angle)
    have hn0 : n = 0 := by
      have h1 : (2 * n : ℝ) < 1 := by linarith
      have h2 : (-1 : ℝ) < 2 * n := by linarith
      have : (n : ℝ) < 1 / 2 := by linarith
      have : (-1 / 2 : ℝ) < n := by linarith
      have : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
      have : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
      omega
    simp [hn0] at e
    exact e
  · intro h
    rw [← Complex.exp_add_pi_mul_I] at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    have angle : ((pi * f : ℝ) : ℂ) = ((pi * (g + 1 + 2 * n) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      push_cast at hn ⊢
      linear_combination hn
    have e : f = g + 1 + 2 * n :=
      mul_left_cancel₀ Real.pi_ne_zero (Complex.ofReal_injective angle)
    have : n < 0 := by exact_mod_cast (show (n : ℝ) < 0 by linarith)
    have : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
    omega

theorem piPositive : ∃ r : ℝ, (pi : ℂ) = r ∧ 0 < r := ⟨pi, rfl, Real.pi_pos⟩

theorem eulerPositive : ∃ r : ℝ, ((Real.exp 1 : ℝ) : ℂ) = r ∧ 0 < r :=
  ⟨Real.exp 1, rfl, Real.exp_pos 1⟩

/- exp. -/

theorem expZero : exp 0 = 1 := Complex.exp_zero

theorem expOne : exp 1 = ((Real.exp 1 : ℝ) : ℂ) := by rw [Complex.ofReal_exp]; simp

/-- Loses the requirement `x ≠ 0` of `log x`, so construction adds it. -/
theorem expLog (x : ℂ) (hx : x ≠ 0) : exp (log x) = x := Complex.exp_log hx

theorem expPeriodic (z : ℂ) (k : ℤ) : exp (z + k * (2 * pi * I)) = exp z := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem expAntiperiodic (z : ℂ) : exp (z + pi * I) = -exp z := Complex.exp_add_pi_mul_I z

/-- `exp (qπi) = (-1)^q` for every `q`, since `log (-1) = πi`. -/
theorem expMinusOnePower (q : ℂ) : exp (q * pi * I) = (-1 : ℂ) ^ q := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
  ring_nf

theorem expNonzero (z : ℂ) : exp z ≠ 0 := Complex.exp_ne_zero z

theorem expPositive (x : ℝ) : ∃ r : ℝ, exp x = r ∧ 0 < r :=
  ⟨Real.exp x, (Complex.ofReal_exp x).symm, Real.exp_pos x⟩

/- log. -/

theorem logOne : log 1 = 0 := Complex.log_one

theorem logE : log ((Real.exp 1 : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_log (Real.exp_pos 1).le, Real.log_exp]; simp

/-- `E^u = exp u` for every complex `u`: the principal power is
    `exp (u · log E)` and `log E = 1`. Construction builds `exp u` for `E^u`. -/
theorem eulerPower (u : ℂ) : ((Real.exp 1 : ℝ) : ℂ) ^ u = exp u := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos 1).ne'), logE,
    one_mul]

theorem logMinusOne : log (-1) = pi * I := Complex.log_neg_one

/-- The imaginary part of the argument decides; facts prove it only for
    real arguments (imaginary part zero). -/
theorem logExpReal (x : ℝ) : log (exp x) = x := by
  rw [← Complex.ofReal_exp, ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]

theorem logExpShift (x : ℝ) (q : ℚ) (hlow : -1 < q) (hhigh : q ≤ 1) :
    log (exp (x + q * pi * I)) = x + q * pi * I := by
  apply Complex.log_exp
  · have : (-1 : ℝ) * pi < q * pi := by
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hlow) Real.pi_pos
    simpa using this
  · have : (q : ℝ) * pi ≤ 1 * pi := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhigh) Real.pi_pos.le
    simpa using this

/-- `(-1)^f = exp (πif)` with `πf` inside the principal strip. -/
theorem logMinusOnePower (f : ℝ) (hlow : -1 < f) (hhigh : f ≤ 1) :
    log ((-1 : ℂ) ^ (f : ℂ)) = f * pi * I := by
  have h := Complex.log_exp (x := (pi : ℂ) * I * f)
    (by simp; nlinarith [Real.pi_pos]) (by simp; nlinarith [Real.pi_pos])
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one, h]
  ring

theorem logNegatedMinusOnePower (f : ℝ) (hlow : 0 < f) (hhigh : f ≤ 2) :
    log (-(-1 : ℂ) ^ (f : ℂ)) = (f - 1) * pi * I := by
  rw [negatedMinusOne, logMinusOnePower (f - 1) (by linarith) (by linarith)]
  push_cast
  ring

theorem logReal (x : ℝ) (hx : 0 < x) : log x = ((Real.log x : ℝ) : ℂ) :=
  (Complex.ofReal_log hx.le).symm

theorem logPositive (x : ℝ) (hx : 1 < x) : ∃ r : ℝ, log x = r ∧ 0 < r :=
  ⟨Real.log x, logReal x (by linarith), Real.log_pos hx⟩

theorem logNegative (x : ℝ) (hx : 0 < x) (hx1 : x < 1) : ∃ r : ℝ, log x = r ∧ r < 0 :=
  ⟨Real.log x, logReal x hx, Real.log_neg hx hx1⟩

/- sin and cos. -/

theorem sinNegate (x : ℂ) : sin (-x) = -sin x := Complex.sin_neg x
theorem cosNegate (x : ℂ) : cos (-x) = cos x := Complex.cos_neg x

theorem sinPeriodic (z : ℂ) (k : ℤ) : sin (z + k * (2 * pi)) = sin z :=
  Complex.sin_add_int_mul_two_pi z k
theorem cosPeriodic (z : ℂ) (k : ℤ) : cos (z + k * (2 * pi)) = cos z :=
  Complex.cos_add_int_mul_two_pi z k

theorem sinAntiperiodic (z : ℂ) : sin (z + pi) = -sin z := Complex.sin_add_pi z
theorem cosAntiperiodic (z : ℂ) : cos (z + pi) = -cos z := Complex.cos_add_pi z

theorem sinSupplement (x : ℂ) : sin (pi - x) = sin x := Complex.sin_pi_sub x
theorem cosSupplement (x : ℂ) : cos (pi - x) = -cos x := Complex.cos_pi_sub x

theorem sinReal (x : ℝ) : sin x = ((Real.sin x : ℝ) : ℂ) := (Complex.ofReal_sin x).symm
theorem cosReal (x : ℝ) : cos x = ((Real.cos x : ℝ) : ℂ) := (Complex.ofReal_cos x).symm

/-- `√t` is Cedar's `t ^ (1/2)`; for a nonnegative real `t` it is Mathlib's
    real square root. -/
theorem squareRootReal (t : ℝ) (ht : 0 ≤ t) : (t : ℂ) ^ (1/2 : ℂ) = ((√t : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ht]; norm_num

theorem squareRootTwo : (2 : ℂ) ^ (1/2 : ℂ) = ((√2 : ℝ) : ℂ) := by
  exact_mod_cast squareRootReal 2 (by norm_num)

theorem squareRootThree : (3 : ℂ) ^ (1/2 : ℂ) = ((√3 : ℝ) : ℂ) := by
  exact_mod_cast squareRootReal 3 (by norm_num)

theorem sinZero : sin 0 = 0 := Complex.sin_zero
theorem cosZero : cos 0 = 1 := Complex.cos_zero

theorem sinPiDivSix : sin ((1/6 : ℚ) * pi) = (1/2 : ℚ) := by
  rw [show ((1/6 : ℚ) : ℂ) * pi = ((pi / 6 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin,
    Real.sin_pi_div_six]; push_cast; ring

theorem sinPiDivFour : sin ((1/4 : ℚ) * pi) = (1/2 : ℚ) * (2 : ℂ) ^ (1/2 : ℂ) := by
  rw [show ((1/4 : ℚ) : ℂ) * pi = ((pi / 4 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin,
    Real.sin_pi_div_four, squareRootTwo]; push_cast; ring

theorem sinPiDivThree : sin ((1/3 : ℚ) * pi) = (1/2 : ℚ) * (3 : ℂ) ^ (1/2 : ℂ) := by
  rw [show ((1/3 : ℚ) : ℂ) * pi = ((pi / 3 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin,
    Real.sin_pi_div_three, squareRootThree]; push_cast; ring

theorem sinPiDivTwo : sin ((1/2 : ℚ) * pi) = 1 := by
  rw [show ((1/2 : ℚ) : ℂ) * pi = ((pi / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin,
    Real.sin_pi_div_two]; simp

theorem cosPiDivSix : cos ((1/6 : ℚ) * pi) = (1/2 : ℚ) * (3 : ℂ) ^ (1/2 : ℂ) := by
  rw [show ((1/6 : ℚ) : ℂ) * pi = ((pi / 6 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos,
    Real.cos_pi_div_six, squareRootThree]; push_cast; ring

theorem cosPiDivFour : cos ((1/4 : ℚ) * pi) = (1/2 : ℚ) * (2 : ℂ) ^ (1/2 : ℂ) := by
  rw [show ((1/4 : ℚ) : ℂ) * pi = ((pi / 4 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos,
    Real.cos_pi_div_four, squareRootTwo]; push_cast; ring

theorem cosPiDivThree : cos ((1/3 : ℚ) * pi) = (1/2 : ℚ) := by
  rw [show ((1/3 : ℚ) : ℂ) * pi = ((pi / 3 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos,
    Real.cos_pi_div_three]; push_cast; ring

theorem cosPiDivTwo : cos ((1/2 : ℚ) * pi) = 0 := by
  rw [show ((1/2 : ℚ) : ℂ) * pi = ((pi / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos,
    Real.cos_pi_div_two]; simp

/- tan: `sin / cos` where `cos ≠ 0`. -/

theorem tanNegate (x : ℂ) : tanValue (-x) = (tanValue x).map (fun t => -t) := by
  classical
  by_cases h : cos x = 0
  · simp [tanValue, TanDefined, Complex.cos_neg, h]
  · simp [tanValue, TanDefined, Complex.cos_neg, Complex.sin_neg, h, neg_div]

theorem tanPeriodic (z : ℂ) (k : ℤ) : tanValue (z + k * pi) = tanValue z := by
  classical
  have hs : sin (k * pi) = 0 := Complex.sin_int_mul_pi k
  have hc : cos (k * pi) ^ 2 = 1 := by
    have := Complex.sin_sq_add_cos_sq (k * pi); rw [hs] at this; simpa using this
  have hc0 : cos (k * pi) ≠ 0 := by
    intro h; rw [h] at hc; norm_num at hc
  have cos_shift : cos (z + k * pi) = cos z * cos (k * pi) := by
    rw [Complex.cos_add, hs, mul_zero, sub_zero]
  have sin_shift : sin (z + k * pi) = sin z * cos (k * pi) := by
    rw [Complex.sin_add, hs, mul_zero, add_zero]
  by_cases h : cos z = 0
  · simp [tanValue, TanDefined, cos_shift, h]
  · have h' : cos z * cos (k * pi) ≠ 0 := mul_ne_zero h hc0
    simp only [tanValue, TanDefined, cos_shift, sin_shift, ne_eq, h', h, not_false_eq_true,
      ite_true, Option.some.injEq]
    field_simp

theorem tanZero : tanValue 0 = some 0 := by simp [tanValue, TanDefined]

theorem tanPiDivSix : tanValue ((1/6 : ℚ) * pi) = some ((1/3 : ℚ) * (3 : ℂ) ^ (1/2 : ℂ)) := by
  rw [tanAt _ (by rw [cosPiDivSix]; simp), sinPiDivSix, cosPiDivSix, squareRootThree]
  have h : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  congr 1
  push_cast
  rw [div_eq_iff (by simp)]
  linear_combination (-1/6 : ℂ) * h

theorem tanPiDivFour : tanValue ((1/4 : ℚ) * pi) = some 1 := by
  rw [tanAt _ (by rw [cosPiDivFour]; simp), sinPiDivFour, cosPiDivFour, div_self]
  simp

theorem tanPiDivThree : tanValue ((1/3 : ℚ) * pi) = some ((3 : ℂ) ^ (1/2 : ℂ)) := by
  rw [tanAt _ (by rw [cosPiDivThree]; simp), sinPiDivThree, cosPiDivThree]
  congr 1
  push_cast
  ring

/-- A pole: construction raises `Undefined`, never Mathlib's `tan (π/2) = 0`. -/
theorem tanPole : tanValue ((1/2 : ℚ) * pi) = none := by
  unfold tanValue TanDefined
  simp only [cosPiDivTwo, ne_eq, not_true_eq_false, ↓reduceIte]

theorem tanReal (x : ℝ) (hx : cos x ≠ 0) : tanValue x = some ((Real.tan x : ℝ) : ℂ) := by
  rw [tanAt _ hx, Complex.ofReal_tan, Complex.tan]

example := logDomain 1
example := logAt 1 one_ne_zero
example := rejectLogZero
example := tanDomain 0
example := tanAt 0 (by simp)
example := imaginaryUnit
example := minusOneAngle (1/3)
example := minusOneCanonical (1/3) (2/3) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
example := piPositive
example := eulerPositive
example := expZero
example := expOne
example := eulerPower 0
example := expLog 1 one_ne_zero
example := expPeriodic 0 1
example := expAntiperiodic 0
example := expMinusOnePower (1/3)
example := expNonzero 0
example := expPositive 0
example := logOne
example := logE
example := logMinusOne
example := logExpReal 0
example := logExpShift 0 1 (by norm_num) le_rfl
example := logMinusOnePower (1/2) (by norm_num) (by norm_num)
example := logNegatedMinusOnePower (1/2) (by norm_num) (by norm_num)
example := logReal 1 one_pos
example := logPositive 2 one_lt_two
example := logNegative (1/2) (by norm_num) (by norm_num)
example := sinNegate 0
example := cosNegate 0
example := sinPeriodic 0 1
example := cosPeriodic 0 1
example := sinAntiperiodic 0
example := cosAntiperiodic 0
example := sinSupplement 0
example := cosSupplement 0
example := sinReal 0
example := cosReal 0
example := squareRootReal 2 (by norm_num)
example := sinZero
example := cosZero
example := sinPiDivSix
example := sinPiDivFour
example := sinPiDivThree
example := sinPiDivTwo
example := cosPiDivSix
example := cosPiDivFour
example := cosPiDivThree
example := cosPiDivTwo
example := tanNegate 0
example := tanPeriodic 0 1
example := tanZero
example := tanPiDivSix
example := tanPiDivFour
example := tanPiDivThree
example := tanPole
example := tanReal 0 (by simp)

end Cedar.Rules
