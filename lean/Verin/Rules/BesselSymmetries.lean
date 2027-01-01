module
public import Verin.Rules.BesselSeries

/-! Symmetries in the order and the argument, recurrences, conjugation, and the
differential equations of the Bessel functions of both kinds.

`nonintegerBesselY` and `nonintegerBesselK` are the quotients by `sin (πν)`.
At an integer order they aren't the functions of the second kind but the junk
value zero of a division by zero, and at the argument zero a power with a
negative exponent is zero too. So each statement about them asks for a
noninteger order and for an argument where the functions have values, also
where the formula alone would hold without that. -/
@[expose] public section
namespace Verin.Rules
open Complex Filter Set
open scoped ComplexConjugate Real Topology

/-! ### Parity and order symmetry -/

/-- `Iₙ(-x) = (-1)ⁿ Iₙ(x)` for integer orders. -/
theorem modifiedBesselIntegerParity (n : ℤ) (x : ℂ) :
    modifiedBesselI n (-x) = (-1) ^ n * modifiedBesselI n x := by
  unfold modifiedBesselI cylindrical
  rw [cpow_intCast, cpow_intCast, neg_div, neg_sq, ← neg_one_mul (x / 2), mul_zpow, mul_assoc]

private theorem modifiedAsOrdinary (n : ℤ) (x : ℂ) :
    modifiedBesselI n x = (I ^ n)⁻¹ * besselJ n (I * x) := by
  unfold modifiedBesselI cylindrical besselJ
  simp only [cpow_intCast, one_mul, mul_div_assoc, mul_zpow, mul_pow, I_sq, neg_one_mul, neg_neg]
  have hn : (I : ℂ) ^ n ≠ 0 := zpow_ne_zero _ I_ne_zero
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- `I₋ₙ(x) = Iₙ(x)` for integer orders, at every argument. -/
theorem modifiedBesselIntegerReflection (n : ℤ) (x : ℂ) :
    modifiedBesselI (-n) x = modifiedBesselI n x := by
  have h := modifiedAsOrdinary (-n) x
  rw [Int.cast_neg] at h
  have hs : I ^ n * (-1 : ℂ) ^ n = (I ^ n)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_right_comm, ← mul_zpow, I_mul_I, ← mul_zpow, neg_one_mul, neg_neg, one_zpow]
  rw [h, modifiedAsOrdinary n x, besselJ_neg_int, zpow_neg, inv_inv, ← mul_assoc, hs]

/-- `K₋ᵥ = Kᵥ`. -/
theorem modifiedBesselSecondReflection {ν x : ℂ} (_hn : sin ((π : ℂ) * ν) ≠ 0) (_hx : x ≠ 0) :
    nonintegerBesselK (-ν) x = nonintegerBesselK ν x := by
  unfold nonintegerBesselK
  rw [mul_neg, sin_neg, neg_neg]
  ring

/-- `J₋ᵥ` from the two functions of positive order. -/
theorem besselFirstReflection {ν x : ℂ} (hn : sin ((π : ℂ) * ν) ≠ 0) (_hx : x ≠ 0) :
    besselJ (-ν) x =
      cos ((π : ℂ) * ν) * besselJ ν x - sin ((π : ℂ) * ν) * nonintegerBesselY ν x := by
  rw [nonintegerBesselY, mul_div_cancel₀ _ hn, sub_sub_cancel]

theorem besselSecondReflection {ν x : ℂ} (hn : sin ((π : ℂ) * ν) ≠ 0) (_hx : x ≠ 0) :
    nonintegerBesselY (-ν) x =
      sin ((π : ℂ) * ν) * besselJ ν x + cos ((π : ℂ) * ν) * nonintegerBesselY ν x := by
  have hq : nonintegerBesselY ν x * sin ((π : ℂ) * ν) =
      cos ((π : ℂ) * ν) * besselJ ν x - besselJ (-ν) x := by
    rw [nonintegerBesselY, div_mul_cancel₀ _ hn]
  have hl : nonintegerBesselY (-ν) x =
      -(cos ((π : ℂ) * ν) * besselJ (-ν) x - besselJ ν x) / sin ((π : ℂ) * ν) := by
    rw [nonintegerBesselY, mul_neg, sin_neg, cos_neg, neg_neg, div_neg, neg_div]
  rw [hl, div_eq_iff hn]
  linear_combination (-(besselJ ν x)) * sin_sq_add_cos_sq ((π : ℂ) * ν) -
    cos ((π : ℂ) * ν) * hq

/-! ### Recurrences in the order -/

theorem modifiedBesselFirstRecurrence (ν : ℂ) {x : ℂ} (hx : x ≠ 0) :
    2 * ν * modifiedBesselI ν x =
      x * modifiedBesselI (ν - 1) x - x * modifiedBesselI (ν + 1) x := by
  have ht : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  have hp : (x / 2) ^ ν = (x / 2) ^ (ν - 1) * (x / 2) := by
    rw [cpow_sub _ _ ht, cpow_one, div_mul_cancel₀ _ ht]
  have hq : (x / 2) ^ (ν + 1) = (x / 2) ^ ν * (x / 2) := by
    rw [cpow_add _ _ ht, cpow_one]
  have hr := regularizedHGFun_zero_singleton_eq_mul_add_mul ν ((x / 2) ^ 2)
  unfold modifiedBesselI cylindrical regularized01
  rw [one_mul, sub_add_cancel, show ν + 1 + 1 = ν + 2 by ring, hq, hr, hp]
  ring

private theorem secondQuotientRecurrence (ν x : ℂ) :
    2 * ν * nonintegerBesselY ν x =
      x * nonintegerBesselY (ν - 1) x + x * nonintegerBesselY (ν + 1) x := by
  have h1 := two_mul_self_mul_besselJ ν x
  have h2 := two_mul_self_mul_besselJ (-ν) x
  unfold nonintegerBesselY
  rw [mul_sub (π : ℂ) ν 1, mul_add (π : ℂ) ν 1, mul_one (π : ℂ), cos_sub_pi,
    sin_sub_pi, cos_add_pi, sin_add_pi,
    show -(ν - 1) = -ν + 1 by ring, show -(ν + 1) = -ν - 1 by ring]
  linear_combination (sin ((π : ℂ) * ν))⁻¹ * cos ((π : ℂ) * ν) * h1 +
    (sin ((π : ℂ) * ν))⁻¹ * h2

private theorem modifiedSecondQuotientRecurrence (ν : ℂ) {x : ℂ} (hx : x ≠ 0) :
    2 * ν * nonintegerBesselK ν x =
      x * nonintegerBesselK (ν + 1) x - x * nonintegerBesselK (ν - 1) x := by
  have h1 := modifiedBesselFirstRecurrence ν hx
  have h2 := modifiedBesselFirstRecurrence (-ν) hx
  unfold nonintegerBesselK
  rw [mul_add (π : ℂ) ν 1, mul_sub (π : ℂ) ν 1, mul_one (π : ℂ), sin_sub_pi, sin_add_pi,
    show -(ν - 1) = -ν + 1 by ring, show -(ν + 1) = -ν - 1 by ring]
  linear_combination (-((π : ℂ) / 2 * (sin ((π : ℂ) * ν))⁻¹)) * (h1 + h2)

theorem besselSecondRecurrence {ν x : ℂ} (_hn : sin ((π : ℂ) * ν) ≠ 0) (_hx : x ≠ 0) :
    2 * ν * nonintegerBesselY ν x =
      x * nonintegerBesselY (ν - 1) x + x * nonintegerBesselY (ν + 1) x :=
  secondQuotientRecurrence ν x

theorem modifiedBesselSecondRecurrence {ν x : ℂ} (_hn : sin ((π : ℂ) * ν) ≠ 0) (hx : x ≠ 0) :
    2 * ν * nonintegerBesselK ν x =
      x * nonintegerBesselK (ν + 1) x - x * nonintegerBesselK (ν - 1) x :=
  modifiedSecondQuotientRecurrence ν hx

/-! ### Differential equations -/

/-- One computation for all four functions. The sign `s` tells the ordinary
from the modified equation, and `e` is the sign of the derivative rule. -/
private theorem equationOfRecurrence {f : ℂ → ℂ → ℂ} {e s ν x : ℂ} (he : e * e = 1)
    (hd : ∀ᶠ z in 𝓝 x, HasDerivAt (f ν) (e * (f (ν - 1) z - s * f (ν + 1) z) / 2) z)
    (hm : HasDerivAt (f (ν - 1)) (e * (f (ν - 1 - 1) x - s * f (ν - 1 + 1) x) / 2) x)
    (hp : HasDerivAt (f (ν + 1)) (e * (f (ν + 1 - 1) x - s * f (ν + 1 + 1) x) / 2) x)
    (hr : ∀ μ, 2 * μ * f μ x = e * x * (f (μ - 1) x + s * f (μ + 1) x)) :
    x ^ 2 * deriv (deriv (f ν)) x + x * deriv (f ν) x + (s * x ^ 2 - ν ^ 2) * f ν x = 0 := by
  have h1 : deriv (f ν) =ᶠ[𝓝 x] fun z => e * (f (ν - 1) z - s * f (ν + 1) z) / 2 :=
    hd.mono fun z hz => hz.deriv
  have h2 := ((hm.fun_sub (hp.const_mul s)).const_mul e).div_const 2
  have r0 := hr ν
  have r1 := hr (ν - 1)
  have r2 := hr (ν + 1)
  have h3 := h1.deriv_eq.trans h2.deriv
  rw [h3, hd.self_of_nhds.deriv]
  rw [sub_add_cancel] at r1 ⊢
  rw [add_sub_cancel_right] at r2 ⊢
  linear_combination (-(e * x / 4)) * r1 - (s * e * x / 4) * r2 - (ν / 2) * r0 -
    (s * x ^ 2 * f ν x) * he

private theorem eventuallySlit {x : ℂ} (hx : x / 2 ∈ slitPlane) :
    ∀ᶠ z : ℂ in 𝓝 x, z / 2 ∈ slitPlane := by
  have hc : ContinuousAt (fun z : ℂ => z / 2) x := by fun_prop
  exact hc.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hx)

private theorem argumentNe {x : ℂ} (hx : x / 2 ∈ slitPlane) : x ≠ 0 := by
  rintro rfl
  exact slitPlane_ne_zero hx (zero_div 2)

/-- Bessel's equation for `Jᵥ`, for every order. -/
theorem besselFirstEquation (ν : ℂ) {x : ℂ} (hx : x / 2 ∈ slitPlane) :
    x ^ 2 * deriv (deriv (besselJ ν)) x + x * deriv (besselJ ν) x +
      (x ^ 2 - ν ^ 2) * besselJ ν x = 0 := by
  have hd (μ z : ℂ) (hz : z / 2 ∈ slitPlane) : HasDerivAt (besselJ μ)
      (1 * (besselJ (μ - 1) z - 1 * besselJ (μ + 1) z) / 2) z :=
    (derivativeBesselFirstKind μ z hz).congr_deriv (by ring)
  have h := equationOfRecurrence (f := besselJ) (e := 1) (s := 1) (ν := ν) (x := x) (one_mul 1)
    ((eventuallySlit hx).mono fun z hz => hd ν z hz) (hd _ x hx) (hd _ x hx)
    (fun μ => by rw [two_mul_self_mul_besselJ]; ring)
  linear_combination h

private theorem sineShift {ν : ℂ} (hn : sin ((π : ℂ) * ν) ≠ 0) :
    sin ((π : ℂ) * (ν - 1)) ≠ 0 ∧ sin ((π : ℂ) * (ν + 1)) ≠ 0 := by
  rw [mul_sub (π : ℂ) ν 1, mul_add (π : ℂ) ν 1, mul_one (π : ℂ), sin_sub_pi, sin_add_pi]
  exact ⟨neg_ne_zero.2 hn, neg_ne_zero.2 hn⟩

/-- Bessel's equation for `Yᵥ`, for noninteger orders. -/
theorem besselSecondEquation {ν x : ℂ} (hx : x / 2 ∈ slitPlane)
    (hn : sin ((π : ℂ) * ν) ≠ 0) :
    x ^ 2 * deriv (deriv (nonintegerBesselY ν)) x + x * deriv (nonintegerBesselY ν) x +
      (x ^ 2 - ν ^ 2) * nonintegerBesselY ν x = 0 := by
  have hd (μ z : ℂ) (hμ : sin ((π : ℂ) * μ) ≠ 0) (hz : z / 2 ∈ slitPlane) :
      HasDerivAt (nonintegerBesselY μ)
        (1 * (nonintegerBesselY (μ - 1) z - 1 * nonintegerBesselY (μ + 1) z) / 2) z :=
    (derivativeBesselSecondKind μ z hz hμ).congr_deriv (by ring)
  have h := equationOfRecurrence (f := nonintegerBesselY) (e := 1) (s := 1) (ν := ν) (x := x)
    (one_mul 1) ((eventuallySlit hx).mono fun z hz => hd ν z hn hz)
    (hd _ x (sineShift hn).1 hx) (hd _ x (sineShift hn).2 hx)
    (fun μ => by rw [secondQuotientRecurrence]; ring)
  linear_combination h

/-- The modified equation for `Iᵥ`, for every order. -/
theorem modifiedBesselFirstEquation (ν : ℂ) {x : ℂ} (hx : x / 2 ∈ slitPlane) :
    x ^ 2 * deriv (deriv (modifiedBesselI ν)) x + x * deriv (modifiedBesselI ν) x -
      (x ^ 2 + ν ^ 2) * modifiedBesselI ν x = 0 := by
  have hd (μ z : ℂ) (hz : z / 2 ∈ slitPlane) : HasDerivAt (modifiedBesselI μ)
      (1 * (modifiedBesselI (μ - 1) z - (-1) * modifiedBesselI (μ + 1) z) / 2) z :=
    (derivativeModifiedBesselFirstKind μ z hz).congr_deriv (by ring)
  have h := equationOfRecurrence (f := modifiedBesselI) (e := 1) (s := -1) (ν := ν) (x := x)
    (one_mul 1) ((eventuallySlit hx).mono fun z hz => hd ν z hz) (hd _ x hx) (hd _ x hx)
    (fun μ => by rw [modifiedBesselFirstRecurrence μ (argumentNe hx)]; ring)
  linear_combination h

/-- The modified equation for `Kᵥ`, for noninteger orders. -/
theorem modifiedBesselSecondEquation {ν x : ℂ} (hx : x / 2 ∈ slitPlane)
    (hn : sin ((π : ℂ) * ν) ≠ 0) :
    x ^ 2 * deriv (deriv (nonintegerBesselK ν)) x + x * deriv (nonintegerBesselK ν) x -
      (x ^ 2 + ν ^ 2) * nonintegerBesselK ν x = 0 := by
  have hd (μ z : ℂ) (hμ : sin ((π : ℂ) * μ) ≠ 0) (hz : z / 2 ∈ slitPlane) :
      HasDerivAt (nonintegerBesselK μ)
        ((-1) * (nonintegerBesselK (μ - 1) z - (-1) * nonintegerBesselK (μ + 1) z) / 2) z :=
    (derivativeModifiedBesselSecondKind μ z hz hμ).congr_deriv (by ring)
  have h := equationOfRecurrence (f := nonintegerBesselK) (e := -1) (s := -1) (ν := ν) (x := x)
    (by norm_num) ((eventuallySlit hx).mono fun z hz => hd ν z hn hz)
    (hd _ x (sineShift hn).1 hx) (hd _ x (sineShift hn).2 hx)
    (fun μ => by rw [modifiedSecondQuotientRecurrence μ (argumentNe hx)]; ring)
  linear_combination h

/-! ### Conjugation -/

theorem regularized01Conjugate (a z : ℂ) :
    regularized01 (conj a) (conj z) = conj (regularized01 a z) := by
  have hs (b w : ℂ) : regularized01 b w =
      ∑' j : ℕ, w ^ j / ((j.factorial : ℂ) * Gamma (b + j)) := by
    simp [regularizedHGFun, FormalMultilinearSeries.sum, regularizedHGFunCoeff, div_eq_mul_inv,
      mul_comm]
  rw [hs, hs, conj_tsum]
  refine tsum_congr fun j => ?_
  rw [map_div₀, map_pow, map_mul, map_natCast, ← Gamma_conj, map_add, map_natCast]

private theorem powerConjugate (ν : ℂ) {x : ℂ} (hx : x / 2 ∈ slitPlane) :
    (conj x / 2) ^ conj ν = conj ((x / 2) ^ ν) := by
  have h := conj_cpow (x / 2) (conj ν) (slitPlane_arg_ne_pi hx)
  rw [conj_conj, map_div₀, map_ofNat] at h
  exact h

private theorem cylindricalConjugate (s ν : ℂ) {x : ℂ} (hx : x / 2 ∈ slitPlane) :
    cylindrical (conj s) (conj ν) (conj x) = conj (cylindrical s ν x) := by
  have h := regularized01Conjugate (ν + 1) (s * (x / 2) ^ 2)
  rw [map_add, map_one, map_mul, map_pow, map_div₀, map_ofNat] at h
  unfold cylindrical
  rw [powerConjugate ν hx, h, map_mul]

/-- Conjugation off the cut. On the negative axis it fails for noninteger
orders, as it does for the power `(x / 2) ^ ν`. -/
theorem modifiedBesselFirstConjugate (ν : ℂ) {x : ℂ} (hx : x / 2 ∈ slitPlane) :
    modifiedBesselI (conj ν) (conj x) = conj (modifiedBesselI ν x) := by
  have h := cylindricalConjugate 1 ν hx
  rw [map_one] at h
  exact h

theorem besselFirstConjugate (ν : ℂ) {x : ℂ} (hx : x / 2 ∈ slitPlane) :
    besselJ (conj ν) (conj x) = conj (besselJ ν x) := by
  have hc (μ t : ℂ) : cylindrical (-1) μ t = besselJ μ t := by
    simp [cylindrical, besselJ, regularized01]
  have h := cylindricalConjugate (-1) ν hx
  rw [map_neg, map_one, hc, hc] at h
  exact h

private theorem trigonometricConjugate (ν : ℂ) :
    sin ((π : ℂ) * conj ν) = conj (sin ((π : ℂ) * ν)) ∧
      cos ((π : ℂ) * conj ν) = conj (cos ((π : ℂ) * ν)) := by
  rw [← sin_conj, ← cos_conj, map_mul, conj_ofReal]
  exact ⟨rfl, rfl⟩

theorem besselSecondConjugate {ν x : ℂ} (_hn : sin ((π : ℂ) * ν) ≠ 0) (hx : x / 2 ∈ slitPlane) :
    nonintegerBesselY (conj ν) (conj x) = conj (nonintegerBesselY ν x) := by
  unfold nonintegerBesselY
  rw [(trigonometricConjugate ν).1, (trigonometricConjugate ν).2, besselFirstConjugate ν hx,
    ← map_neg (starRingEnd ℂ) ν, besselFirstConjugate (-ν) hx, map_div₀, map_sub, map_mul]

theorem modifiedBesselSecondConjugate {ν x : ℂ} (_hn : sin ((π : ℂ) * ν) ≠ 0)
    (hx : x / 2 ∈ slitPlane) :
    nonintegerBesselK (conj ν) (conj x) = conj (nonintegerBesselK ν x) := by
  unfold nonintegerBesselK
  rw [(trigonometricConjugate ν).1, modifiedBesselFirstConjugate ν hx, ← map_neg (starRingEnd ℂ) ν,
    modifiedBesselFirstConjugate (-ν) hx, map_div₀, map_mul, map_sub, map_div₀, conj_ofReal,
    map_ofNat]

end Verin.Rules
