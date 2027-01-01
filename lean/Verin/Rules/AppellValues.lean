module
public import Verin.Rules.HypergeometricSeries

/-! Appell's first function with one variable zero is the Gauss series in the
other variable. The identities are between the series themselves, term by
term. They are stated where the series are the values: in the unit disk, and
for a lower parameter that isn't zero or a negative integer. Outside the disk
the functions are continuations, about which the series say nothing. -/
@[expose] public section
namespace Verin.HypergeometricSeries

private theorem pochZero (a : ℂ) : poch a 0 = 1 := by
  rw [poch, ascPochhammer_zero, Polynomial.eval_one]

private theorem coefficientGauss (a b c : ℂ) (n : ℕ) :
    coefficient [a, b] [c] n = poch a n * poch b n / (poch c n * (n.factorial : ℂ)) := by
  simp only [coefficient, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

private theorem appellCoefficientRight (a b₁ b₂ c : ℂ) (m : ℕ) :
    appellCoefficient a b₁ b₂ c m 0 = coefficient [a, b₁] [c] m := by
  rw [coefficientGauss, appellCoefficient, add_zero, pochZero, mul_one, Nat.factorial_zero,
    Nat.cast_one, mul_one]

private theorem appellCoefficientLeft (a b₁ b₂ c : ℂ) (n : ℕ) :
    appellCoefficient a b₁ b₂ c 0 n = coefficient [a, b₂] [c] n := by
  rw [coefficientGauss, appellCoefficient, zero_add, pochZero, mul_one, Nat.factorial_zero,
    Nat.cast_one, mul_one]

private theorem seriesAtZero (c : ℕ → ℂ) : ∑' n : ℕ, c n * (0 : ℂ) ^ n = c 0 := by
  rw [tsum_eq_single 0 (fun n hn => by rw [zero_pow hn, mul_zero]), pow_zero, mul_one]

end Verin.HypergeometricSeries

namespace Verin.Rules
open Verin.HypergeometricSeries

/-- `F₁(a; b₁, b₂; c; x, 0) = ₂F₁(a, b₁; c; x)`. -/
theorem appellSecondVariableZero (a b₁ b₂ : ℂ) {c x : ℂ} (_hc : ∀ k : ℕ, c ≠ -k) (_hx : ‖x‖ < 1) :
    appell a b₁ b₂ c x 0 = pfq [a, b₁] [c] x := by
  unfold appell pfq
  refine tsum_congr fun m => ?_
  rw [appellXCoefficient, seriesAtZero, appellCoefficientRight]

/-- `F₁(a; b₁, b₂; c; 0, y) = ₂F₁(a, b₂; c; y)`. -/
theorem appellFirstVariableZero (a b₁ b₂ : ℂ) {c y : ℂ} (_hc : ∀ k : ℕ, c ≠ -k) (_hy : ‖y‖ < 1) :
    appell a b₁ b₂ c 0 y = pfq [a, b₂] [c] y := by
  rw [appell, seriesAtZero, appellXCoefficient, pfq]
  exact tsum_congr fun n => by rw [appellCoefficientLeft]

end Verin.Rules
