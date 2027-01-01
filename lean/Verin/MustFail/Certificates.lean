module
public import Verin.Certificates.Antiderivatives
public import Verin.Certificates.DifferentialEquations
public import Verin.Certificates.Fractions
public import Verin.Certificates.HypergeometricTerms
public import Verin.Certificates.Linear
public import Verin.Certificates.Matrices
public import Verin.Certificates.NotPrime
public import Verin.Certificates.PrimalityChains
public import Verin.Certificates.RealRoots
public import Verin.Certificates.Satisfiability
public import Verin.Certificates.SumsOfSquares

/-! Certificates that the checks must refuse. Each is one step from a right one:
a zero denominator, a wrong sign, a count that is off by one, or a missing
strict inequality. -/
@[expose] public section
namespace Verin.MustFail.Certificates
open Verin.Certificates Verin.Certificates.Sparse

/-- With `d = 0` every polynomial would be a member. -/
theorem zeroDenominator : checkMembership 0 one [] = false := by decide +kernel

/-- `1` isn't `0 * x`. -/
theorem wrongCofactor : checkMembership 1 one [([], [(1, [1])])] = false := by decide +kernel

open Linear in
/-- `x ≤ y` and `y ≤ x` have solutions: without a strict inequality the sum
`0 ≤ 0` proves nothing. -/
theorem notStrict : checkInfeasible
    [(1, ⟨[1, -1], .atMost, 0⟩), (1, ⟨[-1, 1], .atMost, 0⟩)] = false := by decide +kernel

open Linear in
/-- A strict inequality with the multiplier zero isn't used. -/
theorem strictUnused : checkInfeasible
    [(0, ⟨[1], .below, 0⟩), (0, ⟨[-1, 1], .atMost, 0⟩)] = false := by decide +kernel

open Linear in
/-- A negative multiplier turns an inequality around. -/
theorem negativeMultiplier : checkInfeasible [(-1, ⟨[], .atMost, 1⟩)] = false := by decide +kernel

open Linear in
/-- The point `(5, 2)` is outside of `x + y ≤ 4`. -/
theorem notFeasible : checkOptimal 1 [1, 1] [(1, ⟨[1, 1], .atMost, 4⟩)] [5, 2] 1 = false := by
  decide +kernel

/-- `-x²` is a square only with a negative weight. -/
theorem negativeWeight : checkSquares 1 [(-1, [2])] [⟨-1, [(1, [1])], one⟩] = false := by
  decide +kernel

/-- `x` divides `x²`, but it isn't the greatest common divisor of `x²` and `x²`. -/
theorem notGreatest : checkGcd [(1, [2])] [(1, [2])] [(1, [1])]
    ⟨1, 1, 1, [(1, [1])], [(1, [1])], [], []⟩ = false := by decide +kernel

open Primality in
/-- 341 = 11 * 31 passes Fermat's test for the base 2. Without a factored
part of 340 there is no proof. -/
theorem pseudoprime : checkSteps [2] [.pocklington 341 []] = false := by decide +kernel

open Primality in
/-- 3215031751 = 151 * 751 * 28351 is a strong pseudoprime to the base 7, so
7 is no witness; 11 is one. -/
theorem strongPseudoprime : checkStrongWitness 3215031751 7 1 1607515875 = false ∧
    checkStrongWitness 3215031751 11 1 1607515875 = true := by decide +kernel

open Primality in
/-- A multiple of the number would pass for a witness against the prime 7. -/
theorem multipleOfPrime : checkStrongWitness 7 14 1 3 = false := by decide +kernel

open Primality in
/-- 9 - 1 = 2 ^ 3, and the witness 8 has the square 1 modulo 9. -/
theorem smallOrder : checkSteps [2] [.pocklington 9 [⟨2, 2, 1, 8⟩]] = false := by decide +kernel

open Primality in
/-- A factor that no earlier step proves prime. -/
theorem unprovenFactor : checkSteps [2] [.pocklington 11 [⟨5, 0, 2, 2⟩]] = false := by
  decide +kernel

/-- `x³ - 3 x + 1` has three roots from -2 to 2, not two. -/
theorem wrongCount : RealRoots.checkCount [1, -3, 0, 1]
    [⟨[-1, 2], 3, 3, [0, -1]⟩, ⟨[1], 4, 9, [-3, -6]⟩, ⟨[], 1, 1, [1, -2]⟩]
    (-2) 1 2 1 2 = false := by
  decide +kernel

/-- An endpoint at the root 1 of `x² - 1`. -/
theorem rootAtEnd : RealRoots.checkCount [-1, 0, 1]
    [⟨[1], 2, 2, [0, -1]⟩, ⟨[], 1, 1, [0, -2]⟩] 1 1 2 1 0 = false := by decide +kernel

/-- `x exp x` isn't an antiderivative of itself. -/
theorem notAntiderivative : checkAntiderivative [[(1, [])], [(1, [0, 1])]] [(1, [1, 1])] 1
    [(1, [1, 1])] 1 1 [] = false := by decide +kernel

/-- `y = x` doesn't solve `y'' - 2 y' + y = 0`. -/
theorem notSolution : checkSolution [[(1, [])]] [([(1, [1])], 0), ([(1, [1])], 1), ([(1, [1])], 2)]
    [(1, [0, 0, 1]), (-2, [0, 1]), (1, [1])] 1 [] = false := by decide +kernel

/-- The equation `y'' = 0` with the jet of `y''` left out of the list: it isn't
taken for zero. -/
theorem missingJet : checkSolution [[(1, [])]] [([(1, [2])], 0), ([(1, [2])], 1)]
    [(1, [0, 0, 1])] 1 [] = false := by decide +kernel

/-- `n 3ⁿ` doesn't solve the recurrence of `n 2ⁿ`. -/
theorem wrongRatio : Recurrences.checkHypergeometric [(3, [])] one [(1, [1])]
    [[(4, [])], [(-4, [])], one] = false := by decide +kernel

/-- A singular matrix has no inverse of any scale but zero. -/
theorem singular : Matrices.checkInverse 2 [[1, 1], [1, 1]] [[1, -1], [-1, 1]] 1 = false := by
  decide +kernel

open Satisfiability in
/-- `x ∨ y` is satisfiable; the clause `¬x` doesn't follow by propagation. -/
theorem notPropagated : checkUnsatisfiable [[(0, true), (1, true)]]
    [.add 2 [(0, false)] [1], .add 3 [] [2, 1]] = false := by decide +kernel

open Satisfiability in
/-- A deleted clause can't be used. -/
theorem deletedClause : checkUnsatisfiable [[(0, true)], [(0, false)]]
    [.delete [1], .add 3 [] [1, 2]] = false := by decide +kernel

/-- **The value at the ends isn't enough**: a step function has the derivative
zero except at one point, where it jumps, and its difference isn't the
integral zero. The continuity in `integralWithExceptions` can't be left out. -/
theorem jumpAtOnePoint : ∃ F : ℝ → ℝ, (∀ x, x ≠ 0 → HasDerivAt F 0 x) ∧ F 1 - F (-1) = 1 := by
  refine ⟨fun x => if 0 < x then 1 else 0, fun x hx => ?_, ?_⟩
  · rcases lt_or_gt_of_ne hx with below | above
    · refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds below] with y hy
      exact ite_eq_right (not_lt.mpr (le_of_lt hy))
    · refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds above] with y hy
      exact ite_eq_left hy
  · norm_num
end Verin.MustFail.Certificates
