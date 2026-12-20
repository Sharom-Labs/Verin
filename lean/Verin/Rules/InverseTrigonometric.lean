module

public import Verin.Rules.Elementary
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Inverse trigonometric functions: `arcsin`, `arccos`, `arctan`, and the
    angle of a point `arctanXY`. Mathlib has no complex `arcsin`, so Verin
    defines each through the principal `log` and the principal square root
    `t ^ (1/2)` (Kahan's formulas, also DLMF's, SymPy's, and mpmath's):

    - `arcsin z = -i log(iz + √(1 - z²))`, total; cuts `(-∞, -1)` and
      `(1, ∞)`, continuous from below on the right cut and from above on the
      left (counterclockwise continuity), odd everywhere;
    - `arccos z = π/2 - arcsin z`, total, the same cuts;
    - `arctan z = (log(1 + iz) - log(1 - iz)) / (2i)`, undefined at `±i`;
      cuts on the imaginary axis beyond `±i`, odd everywhere (Mathlib's
      `Complex.arctan`, one `log` of the quotient, is not odd on the lower
      cut);
    - `arctanXY x y = arg(x + iy)` for real `y`, `x` not both zero, in
      `(-π, π]`; undefined for non-real arguments and at the origin.

    As in `Domains`, `none` denotes an undefined term. -/
public section
namespace Verin.Rules
open Complex (exp log sin cos I arg)
open Real (pi)

@[expose] noncomputable def arcsin (z : ℂ) : ℂ := -I * log (I * z + (1 - z ^ 2) ^ (1/2 : ℂ))

@[expose] noncomputable def arccos (z : ℂ) : ℂ := pi / 2 - arcsin z

@[expose] def ArctanDefined (z : ℂ) : Prop := 1 + z ^ 2 ≠ 0

@[expose] noncomputable def arctanValue (z : ℂ) : Option ℂ := by
  classical
  exact if ArctanDefined z then some ((log (1 + I * z) - log (1 - I * z)) / (2 * I)) else none

@[expose] def ArctanXYDefined (x y : ℂ) : Prop := y.im = 0 ∧ x.im = 0 ∧ (x ≠ 0 ∨ y ≠ 0)

@[expose] noncomputable def arctanXYValue (x y : ℂ) : Option ℂ := by
  classical
  exact if ArctanXYDefined x y then some ((arg (x + y * I) : ℝ) : ℂ) else none

/- Definedness. -/

theorem arctanDomain (z : ℂ) : (arctanValue z).isSome ↔ 1 + z ^ 2 ≠ 0 := by
  classical
  by_cases h : 1 + z ^ 2 = 0 <;> simp [arctanValue, ArctanDefined, h]

theorem arctanAt (z : ℂ) (hz : 1 + z ^ 2 ≠ 0) :
    arctanValue z = some ((log (1 + I * z) - log (1 - I * z)) / (2 * I)) := by
  simp [arctanValue, ArctanDefined, hz]

/-- `arctan` is undefined at `±i`, its logarithmic singularities. -/
theorem rejectArctanImaginaryUnit : arctanValue I = none ∧ arctanValue (-I) = none := by
  constructor <;> simp [arctanValue, ArctanDefined, Complex.I_sq]

theorem arctanXYDomain (x y : ℂ) :
    (arctanXYValue x y).isSome ↔ y.im = 0 ∧ x.im = 0 ∧ (x ≠ 0 ∨ y ≠ 0) := by
  classical
  by_cases h : ArctanXYDefined x y
  · simp only [arctanXYValue, h, ↓reduceIte, Option.isSome_some, true_iff]
    exact h
  · simp only [arctanXYValue, h, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
    exact h

theorem rejectArctanXYOrigin : arctanXYValue 0 0 = none := by
  simp [arctanXYValue, ArctanXYDefined]

/- arcsin. -/

/-- `√w` squares back to `w`. -/
private lemma halfPowerSquare (w : ℂ) : (w ^ (1/2 : ℂ)) ^ 2 = w := by
  rw [one_div]; exact Complex.cpow_ofNat_inv_pow w 2

/-- The principal square root lies in the closed right half-plane. -/
lemma halfPowerRe (w : ℂ) : 0 ≤ (w ^ (1/2 : ℂ)).re := by
  by_cases hw : w = 0
  · subst hw; rw [Complex.zero_cpow (by norm_num)]; simp
  · rw [Complex.cpow_def_of_ne_zero hw, Complex.exp_re]
    apply mul_nonneg (Real.exp_pos _).le
    apply Real.cos_nonneg_of_mem_Icc
    have h1 := Complex.neg_pi_lt_arg w
    have h2 := Complex.arg_le_pi w
    have him : (log w * (1/2 : ℂ)).im = arg w / 2 := by
      simp [Complex.mul_im, Complex.log_im, div_eq_mul_inv]
    rw [him]; constructor <;> linarith

/-- `(iz + √(1 - z²)) (-iz + √(1 - z²)) = 1`. -/
private lemma arcsinProduct (z : ℂ) :
    (I * z + (1 - z ^ 2) ^ (1/2 : ℂ)) * (-(I * z) + (1 - z ^ 2) ^ (1/2 : ℂ)) = 1 := by
  linear_combination halfPowerSquare (1 - z ^ 2) - z ^ 2 * Complex.I_sq

theorem arcsinZero : arcsin 0 = 0 := by
  simp [arcsin]

/-- The table values: `arcsin (sin θ) = θ` on `[-π/2, π/2]` (with
    `sinPiDivSix` and the other `sin` table theorems). -/
theorem arcsinSin (θ : ℝ) (hlow : -(pi / 2) ≤ θ) (hhigh : θ ≤ pi / 2) :
    arcsin (sin θ) = θ := by
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hlow hhigh
  have hs : (1 - sin (θ : ℂ) ^ 2) ^ (1/2 : ℂ) = cos (θ : ℂ) := by
    rw [show 1 - sin (θ : ℂ) ^ 2 = ((Real.cos θ ^ 2 : ℝ) : ℂ) by
      push_cast; linear_combination -Complex.sin_sq_add_cos_sq (θ : ℂ)]
    rw [squareRootReal _ (sq_nonneg _), Real.sqrt_sq hc, Complex.ofReal_cos]
  unfold arcsin
  rw [hs, show I * sin (θ : ℂ) + cos (θ : ℂ) = exp (θ * I) by rw [Complex.exp_mul_I]; ring]
  rw [Complex.log_exp]
  · linear_combination (-(θ : ℂ)) * Complex.I_sq
  · simp; linarith [Real.pi_pos]
  · simp; linarith [Real.pi_pos]

theorem arcsinNegate (z : ℂ) : arcsin (-z) = -arcsin z := by
  have hp := arcsinProduct z
  set s := (1 - z ^ 2) ^ (1/2 : ℂ) with hs
  have hA : I * z + s ≠ 0 := left_ne_zero_of_mul_eq_one hp
  have hinv : (I * z + s)⁻¹ = -(I * z) + s := inv_eq_of_mul_eq_one_right hp
  have harg : arg (I * z + s) ≠ pi := by
    intro h
    rw [Complex.arg_eq_pi_iff] at h
    have hB : ((I * z + s)⁻¹).re < 0 := by
      rw [Complex.inv_re]
      exact div_neg_of_neg_of_pos h.1 (Complex.normSq_pos.2 hA)
    rw [hinv] at hB
    have h1 : (I * z + s).re = (I * z).re + s.re := Complex.add_re _ _
    have h2 : (-(I * z) + s).re = -(I * z).re + s.re := by simp
    have h3 : 0 ≤ s.re := halfPowerRe _
    linarith [h.1]
  unfold arcsin
  rw [neg_sq, mul_neg, ← hs, ← hinv, Complex.log_inv _ harg]
  ring

/-- Sound for every complex `z`, cuts included. -/
theorem sinArcsin (z : ℂ) : sin (arcsin z) = z := by
  have hp := arcsinProduct z
  set s := (1 - z ^ 2) ^ (1/2 : ℂ) with hs
  have hA : I * z + s ≠ 0 := left_ne_zero_of_mul_eq_one hp
  have hinv : (I * z + s)⁻¹ = -(I * z) + s := inv_eq_of_mul_eq_one_right hp
  unfold arcsin
  rw [← hs]
  set L := log (I * z + s) with hL
  rw [Complex.sin]
  rw [show -(-I * L) * I = -L by linear_combination L * Complex.I_sq,
    show -I * L * I = L by linear_combination (-L) * Complex.I_sq,
    Complex.exp_neg, hL, Complex.exp_log hA, hinv]
  linear_combination (-z) * Complex.I_sq

theorem arcsinReal (x : ℝ) (hlow : -1 ≤ x) (hhigh : x ≤ 1) :
    arcsin x = ((Real.arcsin x : ℝ) : ℂ) := by
  have h := arcsinSin (Real.arcsin x) (Real.neg_pi_div_two_le_arcsin x)
    (Real.arcsin_le_pi_div_two x)
  rwa [← Complex.ofReal_sin, Real.sin_arcsin hlow hhigh] at h

theorem arcsinPositive (x : ℝ) (hlow : 0 < x) (hhigh : x ≤ 1) :
    ∃ r : ℝ, arcsin x = r ∧ 0 < r := by
  exact ⟨Real.arcsin x, arcsinReal x (by linarith) hhigh, Real.arcsin_pos.2 hlow⟩

theorem arcsinNegative (x : ℝ) (hlow : -1 ≤ x) (hhigh : x < 0) :
    ∃ r : ℝ, arcsin x = r ∧ r < 0 := by
  exact ⟨Real.arcsin x, arcsinReal x hlow (by linarith), Real.arcsin_lt_zero.2 hhigh⟩

/- arccos. -/

/-- The scaled defining logarithm of principal arccosine, including its
    definedness condition in Verin's partial logarithm. -/
theorem arccosFromLog (z c : ℂ) :
    I * z + (1 - z ^ 2) ^ (1/2 : ℂ) ≠ 0 ∧
    c * pi + (2 * c) * I * log (I * z + (1 - z ^ 2) ^ (1/2 : ℂ)) =
      (2 * c) * arccos z := by
  exact ⟨left_ne_zero_of_mul_eq_one (arcsinProduct z), by unfold arccos arcsin; ring⟩

/-- The table values: `arccos (cos θ) = θ` on `[0, π]` (with the `cos`
    table theorems and `cosSupplement`). -/
theorem arccosCos (θ : ℝ) (hlow : 0 ≤ θ) (hhigh : θ ≤ pi) : arccos (cos θ) = θ := by
  unfold arccos
  have h := arcsinSin (pi / 2 - θ) (by linarith) (by linarith)
  rw [show cos (θ : ℂ) = sin ((pi / 2 - θ : ℝ) : ℂ) by
    push_cast; rw [Complex.sin_pi_div_two_sub]]
  rw [h]; push_cast; ring

theorem arccosNegate (z : ℂ) : arccos (-z) = pi - arccos z := by
  unfold arccos
  rw [arcsinNegate]
  ring

theorem cosArccos (z : ℂ) : cos (arccos z) = z := by
  unfold arccos
  rw [Complex.cos_pi_div_two_sub, sinArcsin]

theorem arccosReal (x : ℝ) (hlow : -1 ≤ x) (hhigh : x ≤ 1) :
    arccos x = ((Real.arccos x : ℝ) : ℂ) := by
  unfold arccos
  rw [arcsinReal x hlow hhigh, Real.arccos_eq_pi_div_two_sub_arcsin]
  push_cast
  ring

theorem arccosNonnegative (x : ℝ) (hlow : -1 ≤ x) (hhigh : x ≤ 1) :
    ∃ r : ℝ, arccos x = r ∧ 0 ≤ r := by
  exact ⟨Real.arccos x, arccosReal x hlow hhigh, Real.arccos_nonneg x⟩

theorem arccosPositive (x : ℝ) (hlow : -1 ≤ x) (hhigh : x < 1) :
    ∃ r : ℝ, arccos x = r ∧ 0 < r := by
  exact ⟨Real.arccos x, arccosReal x hlow hhigh.le, Real.arccos_pos.2 hhigh⟩

/- arctan. -/

/-- `arctan (sin θ / cos θ) = θ` for `|θ| < π/2`. -/
private lemma arctanAngle (θ : ℝ) (hlow : -(pi / 2) < θ) (hhigh : θ < pi / 2) :
    arctanValue ((Real.sin θ / Real.cos θ : ℝ) : ℂ) = some θ := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hlow, hhigh⟩
  have hc' : cos (θ : ℂ) ≠ 0 := by rw [← Complex.ofReal_cos]; exact_mod_cast hc.ne'
  have hP : 1 + I * ((Real.sin θ / Real.cos θ : ℝ) : ℂ) =
      exp (θ * I) * ((Real.cos θ)⁻¹ : ℝ) := by
    rw [Complex.exp_mul_I]; push_cast; field_simp
  have hM : 1 - I * ((Real.sin θ / Real.cos θ : ℝ) : ℂ) =
      exp (-θ * I) * ((Real.cos θ)⁻¹ : ℝ) := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; push_cast; field_simp; ring
  have hdef : 1 + ((Real.sin θ / Real.cos θ : ℝ) : ℂ) ^ 2 ≠ 0 := by
    have : 1 + ((Real.sin θ / Real.cos θ : ℝ) : ℂ) ^ 2 =
        ((1 + (Real.sin θ / Real.cos θ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by positivity : (0 : ℝ) < 1 + (Real.sin θ / Real.cos θ) ^ 2).ne'
  have hr : 0 < (Real.cos θ)⁻¹ := inv_pos.2 hc
  rw [arctanAt _ hdef, hP, hM, Complex.log_mul_ofReal _ hr _ (Complex.exp_ne_zero _),
    Complex.log_mul_ofReal _ hr _ (Complex.exp_ne_zero _), Complex.log_exp, Complex.log_exp]
  · congr 1; field_simp; ring
  all_goals simp; linarith [Real.pi_pos]

theorem arctanZero : arctanValue 0 = some 0 := by
  simp [arctanValue, ArctanDefined]

/-- The table values: `arctan t = θ` where `tan θ = t` and
    `-π/2 < θ < π/2` (with the `tan` table theorems). -/
theorem arctanTan (θ : ℝ) (hlow : -(pi / 2) < θ) (hhigh : θ < pi / 2) (t : ℂ)
    (ht : tanValue θ = some t) : arctanValue t = some θ := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hlow, hhigh⟩
  have hc' : cos (θ : ℂ) ≠ 0 := by rw [← Complex.ofReal_cos]; exact_mod_cast hc.ne'
  rw [tanAt _ hc', Option.some.injEq] at ht
  rw [← ht, show sin (θ : ℂ) / cos (θ : ℂ) = ((Real.sin θ / Real.cos θ : ℝ) : ℂ) by push_cast; rfl]
  exact arctanAngle θ hlow hhigh

theorem arctanNegate (z : ℂ) : arctanValue (-z) = (arctanValue z).map (fun t => -t) := by
  classical
  by_cases h : 1 + z ^ 2 = 0
  · simp [arctanValue, ArctanDefined, h]
  · rw [arctanAt z h, arctanAt (-z) (by rwa [neg_sq])]
    simp only [Option.map_some, Option.some.injEq]
    rw [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
    ring

/-- Loses the requirement `1 + z² ≠ 0` of `arctan z`, so construction adds
    it. -/
theorem tanArctan (z : ℂ) (hz : 1 + z ^ 2 ≠ 0) :
    ∃ w, arctanValue z = some w ∧ tanValue w = some z := by
  have hPM : (1 + I * z) * (1 - I * z) = 1 + z ^ 2 := by
    linear_combination (-z ^ 2) * Complex.I_sq
  rw [← hPM] at hz
  have hP : 1 + I * z ≠ 0 := left_ne_zero_of_mul hz
  have hM : 1 - I * z ≠ 0 := right_ne_zero_of_mul hz
  refine ⟨_, arctanAt z (hPM ▸ hz), ?_⟩
  set w := (log (1 + I * z) - log (1 - I * z)) / (2 * I) with hw
  set p := exp (log (1 + I * z) / 2) with hp
  set m := exp (log (1 - I * z) / 2) with hm
  have hp2 : p ^ 2 = 1 + I * z := by rw [hp, sq, ← Complex.exp_add, add_halves, Complex.exp_log hP]
  have hm2 : m ^ 2 = 1 - I * z := by rw [hm, sq, ← Complex.exp_add, add_halves, Complex.exp_log hM]
  have hp0 : p ≠ 0 := Complex.exp_ne_zero _
  have hm0 : m ≠ 0 := Complex.exp_ne_zero _
  have hwI : w * I = log (1 + I * z) / 2 - log (1 - I * z) / 2 := by
    rw [hw]; field_simp
  have hwI' : -w * I = log (1 - I * z) / 2 - log (1 + I * z) / 2 := by
    rw [neg_mul, hwI]; ring
  have he1 : exp (w * I) = p / m := by rw [hwI, Complex.exp_sub]
  have he2 : exp (-w * I) = m / p := by rw [hwI', Complex.exp_sub]
  have hcos : cos w = (p * m)⁻¹ := by
    rw [Complex.cos, he1, he2]
    field_simp
    linear_combination hp2 + hm2
  have hsin : sin w = z * (p * m)⁻¹ := by
    rw [Complex.sin, he1, he2]
    field_simp
    linear_combination (I * hm2 - I * hp2) - 2 * z * Complex.I_sq
  rw [tanAt _ (by rw [hcos]; exact inv_ne_zero (mul_ne_zero hp0 hm0)), hsin, hcos]
  congr 1
  field_simp

theorem arctanReal (x : ℝ) : arctanValue x = some ((Real.arctan x : ℝ) : ℂ) := by
  have h := arctanAngle (Real.arctan x) (Real.neg_pi_div_two_lt_arctan x)
    (Real.arctan_lt_pi_div_two x)
  rwa [← Real.tan_eq_sin_div_cos, Real.tan_arctan] at h

theorem arctanPositive (x : ℝ) (hx : 0 < x) : ∃ r : ℝ, arctanValue x = some r ∧ 0 < r := by
  exact ⟨Real.arctan x, arctanReal x, Real.arctan_pos.2 hx⟩

theorem arctanNegative (x : ℝ) (hx : x < 0) : ∃ r : ℝ, arctanValue x = some r ∧ r < 0 := by
  exact ⟨Real.arctan x, arctanReal x, Real.arctan_lt_zero.2 hx⟩

/- arctanXY. -/

/-- `arctanXY` of a defined pair is the angle of `x + iy`. -/
private lemma arctanXYAt (x y : ℂ) (h : ArctanXYDefined x y) :
    arctanXYValue x y = some ((arg (x + y * I) : ℝ) : ℂ) := by
  simp [arctanXYValue, h]

private lemma arctanXYRealAt (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) :
    arctanXYValue x y = some ((arg (x + y * I) : ℝ) : ℂ) :=
  arctanXYAt _ _ ⟨by simp, by simp, by exact_mod_cast h⟩

theorem arctanXYRightHalf (x y : ℝ) (hx : 0 < x) :
    arctanXYValue x y = arctanValue ((y / x : ℝ) : ℂ) := by
  rw [arctanXYRealAt x y (Or.inl hx.ne'), arctanReal]
  have hre : ((x : ℂ) + y * I).re = x := by simp
  have him : ((x : ℂ) + y * I).im = y := by simp
  have ht := Complex.tan_arg ((x : ℂ) + y * I)
  rw [hre, him] at ht
  have hb := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre ▸ hx))
  rw [abs_lt] at hb
  rw [← ht, Real.arctan_tan hb.1 hb.2]

theorem arctanXYUpperLeft (x y : ℝ) (hx : x < 0) (hy : 0 ≤ y) :
    arctanXYValue x y = (arctanValue ((y / x : ℝ) : ℂ)).map (fun t => t + (pi : ℂ)) := by
  rw [arctanXYRealAt x y (Or.inl hx.ne), arctanReal]
  have hre : ((x : ℂ) + y * I).re = x := by simp
  have him : ((x : ℂ) + y * I).im = y := by simp
  have ht := Complex.tan_arg ((x : ℂ) + y * I)
  rw [hre, him] at ht
  set a := arg ((x : ℂ) + y * I)
  have h1 : a ≤ pi := Complex.arg_le_pi _
  have h2 : pi / 2 < a := by
    by_contra hc
    rcases Complex.arg_le_pi_div_two_iff.1 (not_lt.1 hc) with h | h
    · rw [hre] at h; linarith
    · rw [him] at h; linarith
  rw [← ht, ← Real.tan_periodic.sub_eq a, Real.arctan_tan (by linarith) (by linarith)]
  simp only [Option.map_some, Option.some.injEq]
  push_cast; ring

theorem arctanXYLowerLeft (x y : ℝ) (hx : x < 0) (hy : y < 0) :
    arctanXYValue x y = (arctanValue ((y / x : ℝ) : ℂ)).map (fun t => t - (pi : ℂ)) := by
  rw [arctanXYRealAt x y (Or.inl hx.ne), arctanReal]
  have hre : ((x : ℂ) + y * I).re = x := by simp
  have him : ((x : ℂ) + y * I).im = y := by simp
  have ht := Complex.tan_arg ((x : ℂ) + y * I)
  rw [hre, him] at ht
  set a := arg ((x : ℂ) + y * I)
  have h1 : -pi < a := Complex.neg_pi_lt_arg _
  have h2 : a < -(pi / 2) := by
    by_contra hc
    rcases Complex.neg_pi_div_two_le_arg_iff.1 (not_lt.1 hc) with h | h
    · rw [hre] at h; linarith
    · rw [him] at h; linarith
  rw [← ht, ← Real.tan_periodic a, Real.arctan_tan (by linarith) (by linarith)]
  simp only [Option.map_some, Option.some.injEq]
  push_cast; ring

theorem arctanXYUp (y : ℝ) (hy : 0 < y) : arctanXYValue 0 y = some (pi / 2) := by
  rw [arctanXYAt _ _ ⟨by simp, by simp, Or.inr (by exact_mod_cast hy.ne')⟩, zero_add,
    Complex.arg_real_mul I hy, Complex.arg_I]
  congr 1

theorem arctanXYDown (y : ℝ) (hy : y < 0) : arctanXYValue 0 y = some (-(pi / 2)) := by
  rw [arctanXYAt _ _ ⟨by simp, by simp, Or.inr (by exact_mod_cast hy.ne)⟩, zero_add,
    show (y : ℂ) * I = ((-y : ℝ) : ℂ) * (-I) by push_cast; ring,
    Complex.arg_real_mul (-I) (neg_pos.2 hy), Complex.arg_neg_I]
  congr 1

/-- Real wherever defined, with the sign of `y`. -/
theorem arctanXYReal (x y : ℂ) (w : ℂ) (h : arctanXYValue x y = some w) : ∃ r : ℝ, w = r := by
  unfold arctanXYValue at h
  split_ifs at h
  exact ⟨_, (Option.some.inj h).symm⟩

theorem arctanXYPositive (x y : ℝ) (hy : 0 < y) :
    ∃ r : ℝ, arctanXYValue x y = some r ∧ 0 < r := by
  refine ⟨_, arctanXYRealAt x y (Or.inr hy.ne'), ?_⟩
  have him : ((x : ℂ) + y * I).im = y := by simp
  apply lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (by rw [him]; exact hy.le))
  intro h
  have := (Complex.arg_eq_zero_iff.1 h.symm).2
  rw [him] at this; linarith

theorem arctanXYNegative (x y : ℝ) (hy : y < 0) :
    ∃ r : ℝ, arctanXYValue x y = some r ∧ r < 0 := by
  refine ⟨_, arctanXYRealAt x y (Or.inr hy.ne), ?_⟩
  have him : ((x : ℂ) + y * I).im = y := by simp
  exact Complex.arg_neg_iff.2 (by rw [him]; exact hy)

example := arctanDomain 0
example := arctanAt 0 (by norm_num)
example := rejectArctanImaginaryUnit
example := arctanXYDomain 1 1
example := rejectArctanXYOrigin
example := arcsinZero
example := arcsinSin 0 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
example := arcsinNegate 0
example := sinArcsin 0
example := arcsinReal 0 (by norm_num) (by norm_num)
example := arcsinPositive 1 one_pos le_rfl
example := arcsinNegative (-1) le_rfl (by norm_num)
example := arccosCos 0 le_rfl Real.pi_pos.le
example := arccosNegate 0
example := cosArccos 0
example := arccosReal 0 (by norm_num) (by norm_num)
example := arccosNonnegative 0 (by norm_num) (by norm_num)
example := arccosPositive 0 (by norm_num) (by norm_num)
example := arctanZero
example := arctanNegate 0
example := tanArctan 0 (by norm_num)
example := arctanReal 0
example := arctanPositive 1 one_pos
example := arctanNegative (-1) (by norm_num)
example := arctanXYRightHalf 1 0 one_pos
example := arctanXYUpperLeft (-1) 0 (by norm_num) le_rfl
example := arctanXYLowerLeft (-1) (-1) (by norm_num) (by norm_num)
example := arctanXYUp 1 one_pos
example := arctanXYDown (-1) (by norm_num)
example := arctanXYPositive 1 1 one_pos
example := arctanXYNegative 1 (-1) (by norm_num)

end Verin.Rules
