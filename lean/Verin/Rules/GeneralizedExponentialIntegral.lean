/- Generalized exponential integral adapted from OSR-Lean, MIT License; see the license notice. -/
module

public import Verin.GammaBranch
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# `ExpIntegralE`

`ExpIntegralE[n, z] = z^(n-1) Γ(1-n, z)` (DLMF 8.19.1), with the incomplete gamma function of
`OSR.Toolkit.IncompleteGamma`; for `Re z > 0` it is `∫_1^∞ t^(-n) e^(-z t) dt`.

Over ℂ it is defined for `z` off the cut `(-∞, 0]`, and for every `z ≠ 0` if `n` is `0` or a negative
integer, where it is `e⁻ᶻ` times a polynomial in `1/z`.  Over ℝ it is defined for `x > 0`, and for
every `x ≠ 0` if `n` is `0` or a negative integer; for the other `n` and `x < 0` Mathematica's value
is not real.  The argument derivative excludes `z = 0`; its convergent integral value there is `1/(n-1)`
for `Re n > 1`.
`complexExpIntegralE_ofReal` says that the complex function extends the real one.

Convention: Mathematica's `ExpIntegralE` (reference.wolfram.com/language/ref/ExpIntegralE.html).
Checked numerically with Wolfram Engine 15.0: `ExpIntegralE[n, z]` minus the formula is below
`1e-9` at `(n, z) = (0.5, 2), (1, 0.4), (2, 1.5), (-2, -0.7), (1.2+i, -1+0.5i), (0, -2), (3, -1-i),
(-1, -1+0.3i), (-0.6, -2+0.4i)`.
-/

namespace Verin.GammaBranch


/-- `z^(n-1) Γ(1-n, z)` over ℂ. -/
noncomputable def complexExpIntegralE (n z : ℂ) : ℂ :=
  z ^ (n - 1) * complexIncompleteGamma (1 - n) z

/-- Where `ExpIntegralE[n, z]` is defined over ℂ. -/
def ExpIntegralEDomain (n : ℂ) : Set ℂ :=
  {z | z ∈ Complex.slitPlane ∨ z ≠ 0 ∧ ∃ k : ℕ, n = -k}

theorem expIntegralEDomain_ne_zero {n z : ℂ} (h : z ∈ ExpIntegralEDomain n) : z ≠ 0 :=
  h.elim Complex.slitPlane_ne_zero And.left

theorem expIntegralEDomain_gamma {n z : ℂ} (h : z ∈ ExpIntegralEDomain n) :
    z ∈ GammaDomain (1 - n) :=
  h.imp id fun ⟨_, k, hk⟩ => ⟨k, by rw [hk]; ring⟩

theorem expIntegralEDomain_sub_one {n z : ℂ} (h : z ∈ ExpIntegralEDomain n) :
    z ∈ ExpIntegralEDomain (n - 1) :=
  h.imp id fun ⟨h0, k, hk⟩ => ⟨h0, k + 1, by rw [hk]; push_cast; ring⟩

/-- A power `z^c` off `(-∞, 0]`, or with an integer exponent. -/
theorem hasDerivAt_cpow_of_int {c z : ℂ}
    (h : z ∈ Complex.slitPlane ∨ z ≠ 0 ∧ ∃ k : ℤ, c = k) :
    HasDerivAt (fun v : ℂ => v ^ c) (c * z ^ (c - 1)) z := by
  rcases h with h | ⟨h0, k, rfl⟩
  · simpa using (hasDerivAt_id z).cpow_const (c := c) h
  · have h1 := hasDerivAt_zpow k z (Or.inl h0)
    have h2 : z ^ ((k : ℂ) - 1) = z ^ (k - 1) := by
      rw [← Complex.cpow_intCast]; push_cast; rfl
    rw [h2]
    exact h1.congr_of_eventuallyEq (.of_forall fun v => Complex.cpow_intCast v k)

/-- `E_n' = -E_(n-1)`. -/
theorem hasDerivAt_complexExpIntegralE {n z : ℂ} (h : z ∈ ExpIntegralEDomain n) :
    HasDerivAt (complexExpIntegralE n) (-complexExpIntegralE (n - 1) z) z := by
  have h0 := expIntegralEDomain_ne_zero h
  have hg := expIntegralEDomain_gamma h
  have h1 := hasDerivAt_cpow_of_int (c := n - 1) (z := z)
    (h.imp id fun ⟨h0, k, hk⟩ => ⟨h0, -(k + 1), by rw [hk]; push_cast; ring⟩)
  refine (h1.fun_mul (hasDerivAt_complexIncompleteGamma hg)).congr_deriv ?_
  have e1 : (1 : ℂ) - (n - 1) = 1 - n + 1 := by ring
  have e2 : z ^ (n - 1) = z ^ (n - 1 - 1) * z := by
    conv_lhs => rw [← sub_add_cancel (n - 1) 1, Complex.cpow_add _ _ h0, Complex.cpow_one]
  have e3 : z ^ (n - 1 - 1) * z ^ (1 - n) = z⁻¹ := by
    rw [← Complex.cpow_add _ _ h0, show n - 1 - 1 + (1 - n) = -1 by ring, Complex.cpow_neg_one]
  have e4 : z ^ (1 - n) = z ^ (1 - n - 1) * z := by
    conv_lhs => rw [← sub_add_cancel (1 - n) 1, Complex.cpow_add _ _ h0, Complex.cpow_one]
  rw [complexExpIntegralE, e1, complexIncompleteGamma_add_one hg, e2]
  rw [e4]
  ring

end Verin.GammaBranch

namespace Verin.Rules
open Verin.GammaBranch

open MeasureTheory Set in
theorem generalizedExponentialIntegralAtZero {n : ℂ} (h : 1 < n.re) :
    (∫ t : ℝ in Ioi 1, (t : ℂ) ^ (-n)) = 1 / (n - 1) := by
  rw [integral_Ioi_cpow_of_lt (by rwa [Complex.neg_re, neg_lt_neg_iff]) zero_lt_one,
    Complex.ofReal_one, Complex.one_cpow, show -n + 1 = -(n - 1) by ring, neg_div_neg_eq]

variable {f : ℂ → ℂ} {z df n : ℂ}

theorem derivativeGeneralizedExponentialIntegral (h : HasDerivAt f df z)
    (hz : f z ∈ ExpIntegralEDomain n) :
    HasDerivAt (fun t => complexExpIntegralE n (f t)) (-complexExpIntegralE (n - 1) (f z) * df) z :=
  (hasDerivAt_complexExpIntegralE hz).comp z h

end Verin.Rules
