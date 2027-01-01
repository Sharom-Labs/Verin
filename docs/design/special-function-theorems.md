# Theorems about special functions

State: proved in Lean and audited. No rule cites one of them yet, so nothing
that Verin shows as proved rests on them. The names are proposals.

Lean's Mathlib has the Bessel function of the first kind and the regularized
hypergeometric series. It has none of the error, exponential, trigonometric,
or Fresnel integrals, no Lambert W, no elliptic integrals, and no Airy
functions. Verin's own definitions of these are in `lean/Verin/Rules`. The
modules below add what was missing around those definitions: symmetry, the
relations between functions, values on cuts, limits, and domains.

## What was added

| Module | Statements |
| --- | --- |
| `EntirePrimitives` | Uniqueness of an entire primitive with value zero at zero, and from it parity, conjugation, and the imaginary argument for erf, erfc, erfi, Si, Shi, S, C, and the entire parts of Ei, Ci, and Chi; derivatives at every point, zero included; C + iS as an error function |
| `IntegralConnections` | Ei = Chi + Shi off the cut; Ei(±iz) from Ci and Si with the exact range of the argument; conjugation off the cut; the values on the cut |
| `IntegralLimits` | Limits at real infinity of Si, Ci, Shi, Chi, Ei, and li; Γ(0, z) on the slit plane; Ei(−x) = −Γ(0, x) |
| `FresnelLimits` | erf along the diagonal; S and C at ±∞ |
| `LambertBranches` | Domains of both real branches, all real solutions of w·eʷ = z, monotonicity, derivatives on the open domains, limits |
| `EllipticCompleteDisk` | The series hypotheses of the K and E derivatives, proved in the unit disk |
| `EllipticCompleteIntegral` | K, E, and Π as integrals, analytic off [1, ∞), equal to the series in the disk |
| `EllipticCompleteContinuation` | Derivatives of K and E on the whole plane off the cut, conjugation, real parameters, m ↦ m/(m − 1) |
| `EllipticCompleteLimits` | K(m) ≥ −log √(1 − m), and K(m) → ∞ as m rises to one |
| `EllipticThirdValues` | Π at characteristic zero with definedness, complete, incomplete, and for real amplitudes of any size |
| `JacobiAmplitude` | The amplitude as a function for 0 ≤ m < 1; derivatives of am and dn without hypotheses; parity; am → ±∞; sn, cn, and dn keep taking their extreme values |
| `JacobiUnitParameter` | At m = 1: arcsin(tanh x) inverts the elliptic integral; sn = tanh, cn = dn = sech; their limits |
| `HypergeometricDomain`, `BinomialSeries` | Derivative and analyticity of pFq on the whole plane or unit disk; agreement with Mathlib's function; permutation and cancellation of parameters, where one series is defined and converges the other is and does, with the same value; ₁F₀; K and E as Gauss series |
| `AppellValues` | F₁ with one variable zero as a Gauss series, in the unit disk and for a lower parameter that is no nonpositive integer |
| `BesselSymmetries` | Parity, reflection in the order, recurrences, conjugation, and the differential equations of J, Y, I, and K; for Y and K at noninteger order and off zero, where their quotient is the function |
| `BesselGrowth` | I_ν(x) → ∞ for every real order, negative ones included, and Bi(x) → ∞ |
| `AirySymmetries` | Derivatives at zero, conjugation, and the Wronskian 1/π |
| `PolylogSymmetries` | Conjugation, and Li_s(z) + Li_s(−z) = 2^(1 − s)·Li_s(z²) for every order wherever z² is off [1, ∞) |
| `PolylogLimits` | The integral of Li_s on the whole cut plane for Re s > 0, real values for z ≤ 0, and Li_s(z) → −∞ as z → −∞ for every real s > 0 |
| `GammaConnections` | Step in the shape, conjugation, and Γ(1/2, z²) = √π·erfc z for Re z > 0 |

## Methods

Two entire functions with the same derivative and the same value at zero are
equal. This gives every identity between the integral functions, without
power series. Across a cut the constant is found from a limit on the real axis.

The tails of Si and Ci and the constant in Γ(0, z) come from a path estimate:
if the derivative along a path is bounded by C·e^(−λs), the total change is at
most C/λ. Applied to the quarter turn from the positive real axis to the
imaginary axis it is Jordan's lemma; applied to a vertical segment it moves
the limit of erf onto the diagonal, which gives the Fresnel integrals.

The complete elliptic integrals are integrals over a compact interval, so
differentiation under the integral gives analyticity off the cut. The
derivative formulas are known in the disk from the series, and the identity
theorem carries them to the rest of the domain.

These arguments are standard; see the NIST Digital Library of Mathematical
Functions, chapters 4, 6, 7, 8, 9, 10, 15, 16, and 19.

## Where the contract and the formula differ on a cut

| Function | On the cut | Theorem |
| --- | --- | --- |
| Ei(x), x < 0 | Verin's real value is the principal value. The complex expression with the principal logarithm is that value plus πi. | `exponentialIntegralOnCut`, `exponentialIntegralReal` |
| li(x), 0 < x < 1 | The same: the complex expression is the real value plus πi. | `logarithmicIntegralOnCut` |
| Ci(−x), Chi(−x), x > 0 | The contract keeps the value from above, Ci(x) + πi and Chi(x) + πi. The theorems prove this value; conjugation fails there and is stated off the cut only. | `cosineIntegralNegative`, `hyperbolicCosineIntegralNegative` |
| K(m), m ≥ 1 | No value. The definition by an integral is total in Lean, so a theorem about values needs the domain as a hypothesis. `completeThirdConjugate` asks for the characteristic off the cut too, and rules about the third kind cite the option-valued versions. At m = 1 the real limit is infinite. | `completeFirstAtOne` |
| E(1) | The value is one, and the integral has it at the branch point itself. | `completeSecondOne` |
| Γ(a, z), z < 0 | A cut unless the shape is a positive integer. | `gammaUpperShift` keeps the shared domain |
| J, Y, I, K at x < 0 | A cut for noninteger order, from the power (x/2)^ν. | The equations and conjugation ask for x/2 off the cut. |

## Rules that can cite these

Nothing below is wired.

| Rule | Theorems |
| --- | --- |
| `integral_real_tail` in `crates/calculus/src/limit/special_functions.rs` | `sineIntegralAtTop`, `sineIntegralAtBot`, `cosineIntegralAtTop`, `cosineIntegralAtBot`, `hyperbolicSineIntegralAtTop`, `hyperbolicSineIntegralAtBot`, `hyperbolicCosineIntegralAtTop`, `exponentialIntegralAtTop`, `exponentialIntegralAtBot`, `logarithmicIntegralAtTop`, `fresnelSineAtTop`, `fresnelSineAtBot`, `fresnelCosineAtTop`, `fresnelCosineAtBot` |
| Lambert W limits, same file | `lambertPrincipalAtTop`, `lambertLowerAtZero` |
| The polylogarithm at −∞ for s > 0, same file | `polylogAtBot` |
| `bessel_airy_at_top`, same file, the infinite limits only | `modifiedBesselFirstAtTop`, `airyBiAtTop` |
| `jacobi_at_top`, same file, for 0 ≤ m < 1 | `jacobiAmplitudeAtTop`, `jacobiAmplitudeAtBot`; toward +∞ `jacobiSnOscillates`, `jacobiCnOscillates`, `jacobiDnOscillates`, toward −∞ `jacobiOscillatesAtBot`; for dn at m = 0 `jacobiDnAtZero`, since the oscillation theorem is empty there |
| `jacobi_at_top`, same file, for m = 1 | `jacobiSnAtOneAtTop`, `jacobiCnAtOneAtTop`, `jacobiDnAtOneAtTop`, `jacobiAmplitudeAtOneAtTop`, and the same four names with `AtBot` toward −∞ |
| The solver's claim that w·eʷ = z has just the two real solutions | `lambertRealSolutions` |
| Argument derivative of Lambert W | `hasDerivAtLambertPrincipal`, `hasDerivAtLambertLower`, which need no continuity hypothesis |
| `elliptic_third_kind_at_characteristic_zero` | `completeEllipticThirdAtCharacteristicZero`, `ellipticThirdAtCharacteristicZero`, `ellipticThirdRealValueAtCharacteristicZero`. |
| `appell_with_one_variable_zero` | `appellFirstVariableZero`, `appellSecondVariableZero`, in the unit disk only |
| Parameter derivatives of K and E, now limited to the disk | `hasDerivAtCompleteFirst`, `hasDerivAtCompleteSecond` for m ≠ 0. At m = 0 the quotients are 0/0, and `hasDerivAtCompleteFirstZero`, `hasDerivAtCompleteSecondZero` apply. |
| Argument derivative of the hypergeometric function | `hasDerivAtHypergeometricEntire` (at most as many upper as lower parameters), `hasDerivAtHypergeometricDisk` (one more, and only for a proved ‖z‖ < 1). The rule drops the disk condition when a series terminates; for that case outside the disk, or with more upper parameters, there is no theorem yet, so the citation must test it. |
| The evaluator's use of m/(m − 1) for K and E | `completeFirstRealReversed`, `completeSecondRealReversed` |

The Appell rule doesn't test that the other variable is in the unit disk.
Outside it the two sides are continued functions without a Lean model, so the
rule must keep its `unproved` reason there.

## Limits

- No asymptotic expansions. The limits zero of Bessel and Airy functions at
  infinity, and the limits of erf in sectors, remain without a theorem.
- Complex branches of Lambert W other than the two real ones have no model.
- The principal Gauss function outside the disk, and Appell's function outside
  the bidisk, have no model.
- Y and K at integer order are limits in the order; only the noninteger
  quotient is modeled, and the theorems about its derivatives say so.
- The incomplete elliptic integrals outside the central strip are modeled for
  real amplitudes only.
- Appell's reduction outside the unit disk stays unproved. The rule doesn't
  test the disk.
- The real limits say nothing about a complex argument that grows along
  another direction.

## Open choices

| Question | Recommendation |
| --- | --- |
| Should the citation for K and E use the integral or the series definition? | The integral, since the series has the meaning of K only in the disk. The agreement theorem keeps the older statements valid. |
| Should `realLambertW` stay public? It is a total function that is zero off the domain. | Yes, for the derivative statements. Rules about values should cite `realLambertWValue`, which has no value off the domain. |
| Should Ei and li on their cuts show a complex value? | No. The contract's real principal value is the useful one, and the theorem records the difference. |
