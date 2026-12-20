module

public import Verin.Rules.Elementary
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Hyperbolic functions `sinh`, `cosh`, `tanh` and their inverses
    `arsinh`, `arcosh`, `artanh`. `sinh` and `cosh` are Mathlib's (total);
    `tanh` is `sinh / cosh`, undefined where `cosh` vanishes (Mathlib's
    `tanh` is junk there). Mathlib's inverses are real only, so Verin defines
    the complex ones through the principal `log` and square root `t ^ (1/2)`
    (Kahan's formulas, also DLMF's, SymPy's, and mpmath's):

    - `arsinh z = log(z + √(1 + z²))`, total; cuts on the imaginary axis
      beyond `±i`, odd everywhere;
    - `arcosh z = log(z + √(z + 1) √(z - 1))`, total; cut `(-∞, 1)`. Not
      `log(z + √(z² - 1))`, which differs on the left half-plane
      (`MustFail.arcoshSquareForm`);
    - `artanh z = (log(1 + z) - log(1 - z)) / 2`, undefined at `±1`; cuts
      `(-∞, -1]` and `[1, ∞)`, odd everywhere.

    As in `Domains`, `none` denotes an undefined term. -/
public section
namespace Verin.Rules
open Complex (exp log sin cos sinh cosh I)
open Real (pi)

@[expose] def TanhDefined (z : ℂ) : Prop := cosh z ≠ 0

@[expose] noncomputable def tanhValue (z : ℂ) : Option ℂ := by
  classical
  exact if TanhDefined z then some (sinh z / cosh z) else none

@[expose] noncomputable def arsinh (z : ℂ) : ℂ := log (z + (1 + z ^ 2) ^ (1/2 : ℂ))

@[expose] noncomputable def arcosh (z : ℂ) : ℂ :=
  log (z + (z + 1) ^ (1/2 : ℂ) * (z - 1) ^ (1/2 : ℂ))

@[expose] def ArtanhDefined (z : ℂ) : Prop := 1 - z ^ 2 ≠ 0

@[expose] noncomputable def artanhValue (z : ℂ) : Option ℂ := by
  classical
  exact if ArtanhDefined z then some ((log (1 + z) - log (1 - z)) / 2) else none

/- Definedness. -/

theorem tanhDomain (z : ℂ) : (tanhValue z).isSome ↔ cosh z ≠ 0 := by
  classical
  by_cases h : cosh z = 0 <;> simp [tanhValue, TanhDefined, h]

theorem tanhAt (z : ℂ) (hz : cosh z ≠ 0) : tanhValue z = some (sinh z / cosh z) := by
  simp [tanhValue, TanhDefined, hz]

theorem artanhDomain (z : ℂ) : (artanhValue z).isSome ↔ 1 - z ^ 2 ≠ 0 := by
  classical
  by_cases h : 1 - z ^ 2 = 0 <;> simp [artanhValue, ArtanhDefined, h]

theorem artanhAt (z : ℂ) (hz : 1 - z ^ 2 ≠ 0) :
    artanhValue z = some ((log (1 + z) - log (1 - z)) / 2) := by
  simp [artanhValue, ArtanhDefined, hz]

/-- `artanh` is undefined at `±1`, its logarithmic singularities. -/
theorem rejectArtanhOne : artanhValue 1 = none ∧ artanhValue (-1) = none := by
  constructor <;> simp [artanhValue, ArtanhDefined]

/- sinh, cosh, tanh. -/

theorem sinhZero : sinh 0 = 0 := by
  exact Complex.sinh_zero

theorem coshZero : cosh 0 = 1 := by
  exact Complex.cosh_zero

theorem tanhZero : tanhValue 0 = some 0 := by
  simp [tanhValue, TanhDefined]

theorem sinhNegate (z : ℂ) : sinh (-z) = -sinh z := by
  exact Complex.sinh_neg z

theorem coshNegate (z : ℂ) : cosh (-z) = cosh z := by
  exact Complex.cosh_neg z

theorem tanhNegate (z : ℂ) : tanhValue (-z) = (tanhValue z).map (fun t => -t) := by
  classical
  by_cases h : cosh z = 0
  · simp [tanhValue, TanhDefined, Complex.cosh_neg, h]
  · simp [tanhValue, TanhDefined, Complex.cosh_neg, Complex.sinh_neg, h, neg_div]

/-- Rotate an imaginary argument to the circular sine. -/
theorem sinhImaginary (z : ℂ) : sinh (z * I) = I * sin z := by
  rw [Complex.sinh_mul_I, mul_comm]

/-- Rotate an imaginary argument to the circular cosine. -/
theorem coshImaginary (z : ℂ) : cosh (z * I) = cos z :=
  Complex.cosh_mul_I z

/-- Rotation preserves the pole, not Mathlib's junk value at the pole. -/
theorem tanhImaginary (z : ℂ) : tanhValue (z * I) = (tanValue z).map (I * ·) := by
  classical
  by_cases h : cos z = 0
  · simp [tanhValue, TanhDefined, tanValue, TanDefined, coshImaginary, h]
  · rw [tanhAt _ (by rwa [coshImaginary]), tanAt _ h, sinhImaginary, coshImaginary]
    simp [mul_div_assoc]

/-- At the logarithm of a nonzero number: `exp (log r) = r`. -/
theorem sinhLog (r : ℂ) (hr : r ≠ 0) : sinh (log r) = (r - r⁻¹) / 2 := by
  have e := Complex.two_sinh (log r)
  rw [Complex.exp_neg, Complex.exp_log hr] at e
  linear_combination e / 2

theorem coshLog (r : ℂ) (hr : r ≠ 0) : cosh (log r) = (r + r⁻¹) / 2 := by
  have e := Complex.two_cosh (log r)
  rw [Complex.exp_neg, Complex.exp_log hr] at e
  linear_combination e / 2

theorem tanhLog (r : ℂ) (hr : r ≠ 0) (hs : r ^ 2 + 1 ≠ 0) :
    tanhValue (log r) = some ((r ^ 2 - 1) / (r ^ 2 + 1)) := by
  have hc : cosh (log r) ≠ 0 := by
    rw [coshLog r hr]
    intro h
    apply hs
    have e : (r + r⁻¹) / 2 * (2 * r) = r ^ 2 + 1 := by field_simp
    rw [← e, h, zero_mul]
  rw [tanhAt _ hc, sinhLog r hr, coshLog r hr]
  congr 1
  field_simp

theorem sinhReal (x : ℝ) : sinh x = ((Real.sinh x : ℝ) : ℂ) := by
  exact (Complex.ofReal_sinh x).symm

theorem coshReal (x : ℝ) : cosh x = ((Real.cosh x : ℝ) : ℂ) := by
  exact (Complex.ofReal_cosh x).symm

theorem tanhReal (x : ℝ) : tanhValue x = some ((Real.tanh x : ℝ) : ℂ) := by
  have hc : cosh (x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]; exact_mod_cast (Real.cosh_pos x).ne'
  rw [tanhAt _ hc, Complex.ofReal_tanh, Complex.tanh_eq_sinh_div_cosh]

theorem coshPositive (x : ℝ) : ∃ r : ℝ, cosh x = r ∧ 0 < r := by
  exact ⟨Real.cosh x, coshReal x, Real.cosh_pos x⟩

theorem sinhPositive (x : ℝ) (hx : 0 < x) : ∃ r : ℝ, sinh x = r ∧ 0 < r := by
  exact ⟨Real.sinh x, sinhReal x, Real.sinh_pos_iff.mpr hx⟩

theorem sinhNegative (x : ℝ) (hx : x < 0) : ∃ r : ℝ, sinh x = r ∧ r < 0 := by
  exact ⟨Real.sinh x, sinhReal x, Real.sinh_neg_iff.mpr hx⟩

theorem tanhPositive (x : ℝ) (hx : 0 < x) : ∃ r : ℝ, tanhValue x = some r ∧ 0 < r := by
  refine ⟨Real.tanh x, tanhReal x, ?_⟩
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

theorem tanhNegative (x : ℝ) (hx : x < 0) : ∃ r : ℝ, tanhValue x = some r ∧ r < 0 := by
  refine ⟨Real.tanh x, tanhReal x, ?_⟩
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_neg_of_neg_of_pos (Real.sinh_neg_iff.mpr hx) (Real.cosh_pos x)

/- arsinh. -/

/-- The principal square root `t ^ (1/2)` squares back to `t`. -/
lemma squareRootSquared (t : ℂ) : (t ^ (1/2 : ℂ)) ^ 2 = t := by
  rw [one_div]; exact Complex.cpow_ofNat_inv_pow t 2

/-- The principal square root lies in the closed right half-plane. -/
lemma squareRootRe (t : ℂ) : 0 ≤ (t ^ (1/2 : ℂ)).re := by
  rw [one_div, Complex.cpow_inv_two_re]; exact Real.sqrt_nonneg _

/-- The principal square root of a nonpositive real `-t` is `i √t`. -/
lemma squareRootNegativeReal (t : ℝ) (ht : 0 ≤ t) :
    ((-t : ℝ) : ℂ) ^ (1/2 : ℂ) = I * ((√t : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [one_div, Complex.cpow_inv_two_re]
    simp [abs_of_nonneg ht]
  · rw [one_div, Complex.cpow_inv_two_im_eq_sqrt (by simp)]
    simp [abs_of_nonneg ht]

private lemma arsinhProduct (z : ℂ) :
    (z + (1 + z ^ 2) ^ (1/2 : ℂ)) * (-z + (1 + z ^ 2) ^ (1/2 : ℂ)) = 1 := by
  linear_combination squareRootSquared (1 + z ^ 2)

theorem arsinhZero : arsinh 0 = 0 := by
  simp [arsinh]

theorem arsinhNegate (z : ℂ) : arsinh (-z) = -arsinh z := by
  unfold arsinh
  rw [neg_sq]
  have hp := arsinhProduct z
  set s := (1 + z ^ 2) ^ (1/2 : ℂ) with hs
  have hA : z + s ≠ 0 := left_ne_zero_of_mul_eq_one hp
  have hinv : (z + s)⁻¹ = -z + s := inv_eq_of_mul_eq_one_right hp
  have harg : (z + s).arg ≠ pi := by
    intro h
    obtain ⟨hre, -⟩ := Complex.arg_eq_pi_iff.mp h
    have hsum : (z + s).re + (-z + s).re = 2 * s.re := by simp; ring
    have hneg : (-z + s).re < 0 := by
      rw [← hinv, Complex.inv_re]
      exact div_neg_of_neg_of_pos hre (Complex.normSq_pos.mpr hA)
    linarith [squareRootRe (1 + z ^ 2)]
  rw [← hinv, Complex.log_inv _ harg]

/-- Sound for every complex `z`, cuts included. -/
theorem sinhArsinh (z : ℂ) : sinh (arsinh z) = z := by
  unfold arsinh
  have hp := arsinhProduct z
  have hA := left_ne_zero_of_mul_eq_one hp
  rw [sinhLog _ hA, inv_eq_of_mul_eq_one_right hp]
  ring

theorem arsinhReal (x : ℝ) : arsinh x = ((Real.arsinh x : ℝ) : ℂ) := by
  unfold arsinh
  have hpos : 0 < x + √(1 + x ^ 2) := by rw [← Real.exp_arsinh]; exact Real.exp_pos _
  rw [show (1 + (x : ℂ) ^ 2) = ((1 + x ^ 2 : ℝ) : ℂ) by push_cast; ring,
    squareRootReal _ (by positivity), Real.arsinh, Complex.ofReal_log hpos.le]
  push_cast
  rfl

theorem arsinhPositive (x : ℝ) (hx : 0 < x) : ∃ r : ℝ, arsinh x = r ∧ 0 < r := by
  exact ⟨Real.arsinh x, arsinhReal x, Real.arsinh_pos_iff.mpr hx⟩

theorem arsinhNegative (x : ℝ) (hx : x < 0) : ∃ r : ℝ, arsinh x = r ∧ r < 0 := by
  exact ⟨Real.arsinh x, arsinhReal x, Real.arsinh_neg_iff.mpr hx⟩

/- arcosh. -/

/-- The table values: `arcosh (cos θ) = θ i` on `[0, π]` (with the `cos`
    table theorems and `cosSupplement`); `θ = 0` gives `arcosh 1 = 0`. -/
theorem arcoshCos (θ : ℝ) (hlow : 0 ≤ θ) (hhigh : θ ≤ pi) : arcosh (cos θ) = θ * I := by
  unfold arcosh
  have hc1 := Real.neg_one_le_cos θ
  have hc2 := Real.cos_le_one θ
  rw [← Complex.ofReal_cos,
    show ((Real.cos θ : ℝ) : ℂ) + 1 = ((1 + Real.cos θ : ℝ) : ℂ) by push_cast; ring,
    show ((Real.cos θ : ℝ) : ℂ) - 1 = ((-(1 - Real.cos θ) : ℝ) : ℂ) by push_cast; ring,
    squareRootReal _ (by linarith), squareRootNegativeReal _ (by linarith)]
  have hs : √(1 + Real.cos θ) * √(1 - Real.cos θ) = Real.sin θ := by
    rw [← Real.sqrt_mul (by linarith),
      show (1 + Real.cos θ) * (1 - Real.cos θ) = Real.sin θ ^ 2 by
        nlinarith [Real.sin_sq_add_cos_sq θ],
      Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hlow hhigh)]
  have he : ((Real.cos θ : ℝ) : ℂ) + ((√(1 + Real.cos θ) : ℝ) : ℂ) * (I * ((√(1 - Real.cos θ) : ℝ) : ℂ))
      = exp (θ * I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← hs]
    push_cast
    ring
  rw [he, Complex.log_exp] <;> simp <;> linarith [Real.pi_pos]

/-- Sound for every complex `z`, cuts included. -/
theorem coshArcosh (z : ℂ) : cosh (arcosh z) = z := by
  unfold arcosh
  have hpq : ((z + 1) ^ (1/2 : ℂ) * (z - 1) ^ (1/2 : ℂ)) ^ 2 = z ^ 2 - 1 := by
    rw [mul_pow, squareRootSquared, squareRootSquared]; ring
  have hp : (z + (z + 1) ^ (1/2 : ℂ) * (z - 1) ^ (1/2 : ℂ)) *
      (z - (z + 1) ^ (1/2 : ℂ) * (z - 1) ^ (1/2 : ℂ)) = 1 := by
    linear_combination (-1 : ℂ) * hpq
  rw [coshLog _ (left_ne_zero_of_mul_eq_one hp), inv_eq_of_mul_eq_one_right hp]
  ring

private lemma arcoshOfReal (x : ℝ) (hx : 1 ≤ x) :
    0 < x + √(x + 1) * √(x - 1) ∧
      arcosh x = ((Real.log (x + √(x + 1) * √(x - 1)) : ℝ) : ℂ) := by
  have hpos : 0 < x + √(x + 1) * √(x - 1) := by
    have := mul_nonneg (Real.sqrt_nonneg (x + 1)) (Real.sqrt_nonneg (x - 1))
    linarith
  refine ⟨hpos, ?_⟩
  unfold arcosh
  rw [show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; ring,
    show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring,
    squareRootReal _ (by linarith), squareRootReal _ (by linarith), Complex.ofReal_log hpos.le]
  push_cast
  rfl

theorem arcoshNonnegative (x : ℝ) (hx : 1 ≤ x) : ∃ r : ℝ, arcosh x = r ∧ 0 ≤ r := by
  obtain ⟨hpos, hv⟩ := arcoshOfReal x hx
  refine ⟨_, hv, Real.log_nonneg ?_⟩
  have := mul_nonneg (Real.sqrt_nonneg (x + 1)) (Real.sqrt_nonneg (x - 1))
  linarith

theorem arcoshPositive (x : ℝ) (hx : 1 < x) : ∃ r : ℝ, arcosh x = r ∧ 0 < r := by
  obtain ⟨hpos, hv⟩ := arcoshOfReal x hx.le
  refine ⟨_, hv, Real.log_pos ?_⟩
  have := mul_pos (Real.sqrt_pos.mpr (show (0 : ℝ) < x + 1 by linarith))
    (Real.sqrt_pos.mpr (show (0 : ℝ) < x - 1 by linarith))
  linarith

/- artanh. -/

theorem artanhZero : artanhValue 0 = some 0 := by
  simp [artanhValue, ArtanhDefined]

theorem artanhNegate (z : ℂ) : artanhValue (-z) = (artanhValue z).map (fun t => -t) := by
  classical
  by_cases h : 1 - z ^ 2 = 0
  · simp [artanhValue, ArtanhDefined, h]
  · simp only [artanhValue, ArtanhDefined, neg_sq, ne_eq, h, not_false_eq_true, ite_true,
      Option.map_some, Option.some.injEq]
    rw [sub_neg_eq_add, ← sub_eq_add_neg]
    ring

/-- Loses the requirement `1 - z² ≠ 0` of `artanh z`, so construction adds
    it. -/
theorem tanhArtanh (z : ℂ) (hz : 1 - z ^ 2 ≠ 0) :
    ∃ w, artanhValue z = some w ∧ tanhValue w = some z := by
  have h1 : 1 + z ≠ 0 := by intro h; apply hz; linear_combination (1 - z) * h
  have h2 : 1 - z ≠ 0 := by intro h; apply hz; linear_combination (1 + z) * h
  refine ⟨_, artanhAt z hz, ?_⟩
  set w := (log (1 + z) - log (1 - z)) / 2 with hw
  set a := exp (log (1 + z) / 2) with ha_def
  set b := exp (log (1 - z) / 2) with hb_def
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have hb : b ≠ 0 := Complex.exp_ne_zero _
  have ha2 : a ^ 2 = 1 + z := by rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log h1]
  have hb2 : b ^ 2 = 1 - z := by rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log h2]
  have hew : exp w = a / b := by
    rw [hw, show (log (1 + z) - log (1 - z)) / 2 = log (1 + z) / 2 - log (1 - z) / 2 by ring,
      Complex.exp_sub]
  have hnw : exp (-w) = b / a := by
    rw [hw, show -((log (1 + z) - log (1 - z)) / 2) = log (1 - z) / 2 - log (1 + z) / 2 by ring,
      Complex.exp_sub]
  have e1 : a / b * (a * b) = a ^ 2 := by field_simp
  have e2 : b / a * (a * b) = b ^ 2 := by field_simp
  have hc : cosh w * (a * b) = 1 := by
    have e := Complex.two_cosh w
    rw [hew, hnw] at e
    linear_combination (a * b / 2) * e + e1 / 2 + e2 / 2 + ha2 / 2 + hb2 / 2
  have hs : sinh w * (a * b) = z := by
    have e := Complex.two_sinh w
    rw [hew, hnw] at e
    linear_combination (a * b / 2) * e + e1 / 2 - e2 / 2 + ha2 / 2 - hb2 / 2
  have hc0 : cosh w ≠ 0 := left_ne_zero_of_mul_eq_one hc
  rw [tanhAt w hc0]
  congr 1
  rw [div_eq_iff hc0]
  linear_combination (-sinh w) * hc + cosh w * hs

private lemma artanhOfReal (x : ℝ) (hlow : -1 < x) (hhigh : x < 1) :
    artanhValue x = some (((Real.log (1 + x) - Real.log (1 - x)) / 2 : ℝ) : ℂ) := by
  have h : 1 - (x : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < 1 - x ^ 2 by nlinarith).ne'
  rw [artanhAt _ h, show (1 : ℂ) + x = ((1 + x : ℝ) : ℂ) by push_cast; ring,
    show (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_log (by linarith), ← Complex.ofReal_log (by linarith)]
  push_cast
  rfl

theorem artanhReal (x : ℝ) (hlow : -1 < x) (hhigh : x < 1) :
    ∃ r : ℝ, artanhValue x = some r := by
  exact ⟨_, artanhOfReal x hlow hhigh⟩

theorem artanhPositive (x : ℝ) (hlow : 0 < x) (hhigh : x < 1) :
    ∃ r : ℝ, artanhValue x = some r ∧ 0 < r := by
  refine ⟨_, artanhOfReal x (by linarith) hhigh, ?_⟩
  have := Real.log_lt_log (by linarith) (show 1 - x < 1 + x by linarith)
  linarith

theorem artanhNegative (x : ℝ) (hlow : -1 < x) (hhigh : x < 0) :
    ∃ r : ℝ, artanhValue x = some r ∧ r < 0 := by
  refine ⟨_, artanhOfReal x hlow (by linarith), ?_⟩
  have := Real.log_lt_log (by linarith) (show 1 + x < 1 - x by linarith)
  linarith

example := tanhDomain 0
example := tanhAt 0 (by simp)
example := artanhDomain 0
example := artanhAt 0 (by norm_num)
example := rejectArtanhOne
example := sinhZero
example := coshZero
example := tanhZero
example := sinhNegate 0
example := coshNegate 0
example := tanhNegate 0
example := sinhLog 2 (by norm_num)
example := coshLog 2 (by norm_num)
example := tanhLog 2 (by norm_num) (by norm_num)
example := sinhReal 0
example := coshReal 0
example := tanhReal 0
example := coshPositive 0
example := sinhPositive 1 one_pos
example := sinhNegative (-1) (by norm_num)
example := tanhPositive 1 one_pos
example := tanhNegative (-1) (by norm_num)
example := arsinhZero
example := arsinhNegate 0
example := sinhArsinh 0
example := arsinhReal 0
example := arsinhPositive 1 one_pos
example := arsinhNegative (-1) (by norm_num)
example := arcoshCos 0 le_rfl Real.pi_pos.le
example := coshArcosh 0
example := arcoshNonnegative 1 le_rfl
example := arcoshPositive 2 one_lt_two
example := artanhZero
example := artanhNegate 0
example := tanhArtanh 0 (by norm_num)
example := artanhReal 0 (by norm_num) (by norm_num)
example := artanhPositive (1/2) (by norm_num) (by norm_num)
example := artanhNegative (-1/2) (by norm_num) (by norm_num)

end Verin.Rules
