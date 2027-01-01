module
public import Verin.Certificates.Antiderivatives
public import Verin.Certificates.DifferentialEquations
public import Verin.Certificates.Fractions
public import Verin.Certificates.HypergeometricTerms
public import Verin.Certificates.Ideals
public import Verin.Certificates.Linear
public import Verin.Certificates.Matrices
public import Verin.Certificates.NotPrime
public import Verin.Certificates.PrimalityChains
public import Verin.Certificates.RealRoots
public import Verin.Certificates.Recurrences
public import Verin.Certificates.Satisfiability
public import Verin.Certificates.Saturation
public import Verin.Certificates.SumsOfSquares
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! One certificate of each kind, checked by the kernel. The statements are
written out where the meaning isn't clear from the lists. -/
@[expose] public section
namespace Verin.Replay.Certificates
open Verin.Certificates Verin.Certificates.Sparse

/-! ### Ideals -/

/-- The generators `x² + y² - 1` and `x - y`, with cofactors. -/
def circleAndLine : List (Sparse × Sparse) :=
  [([(1, [])], [(1, [2]), (1, [0, 2]), (-1, [])]),
   ([(-1, [1]), (-1, [0, 1])], [(1, [1]), (-1, [0, 1])])]

/-- `2 y² - 1` vanishes where the line meets the circle. -/
theorem circleMeetsLine {x y : ℚ} (circle : x ^ 2 + y ^ 2 - 1 = 0) (line : x - y = 0) :
    2 * y ^ 2 - 1 = 0 := by
  have h : checkMembership 1 [(2, [0, 2]), (-1, [])] circleAndLine = true := by decide +kernel
  have z := vanishes (fun i => if i = 0 then x else y) h (by
    intro row mem
    simp only [circleAndLine, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · simp [value, monomialValue]
      linear_combination circle
    · simp [value, monomialValue]
      linear_combination line)
  simp [value, monomialValue] at z
  linear_combination z

/-- `x = 0` and `x y = 1` have no common solution. -/
theorem noCommonZeroExample (v : ℕ → ℂ) :
    ¬ ∀ row ∈ ([([(1, [0, 1])], [(1, [1])]), ([(-1, [])], [(1, [1, 1]), (-1, [])])] :
      List (Sparse × Sparse)), value v row.2 = 0 :=
  noCommonZero (d := 1) v (by decide +kernel)

/-- `x² = 0` leaves no point with `x ≠ 0`: `1 = t² x² + (1 + t x) (1 - t x)`. -/
theorem emptyCaseExample :
    ¬ ∃ v : ℕ → ℂ, (∀ row ∈ ([([(1, [2])], [(1, [2])])] : List (Sparse × Sparse)),
      value v row.2 = 0) ∧ value v [(1, [1])] ≠ 0 :=
  emptyCase (d := 1) (c := [(1, [1, 1]), (1, [])]) (by decide +kernel)

/-! ### Inequalities -/

open Linear in
/-- `x < y` and `y ≤ x`. -/
theorem strictInfeasible : ¬ ∃ x : ℕ → ℝ, Feasible
    [(1, ⟨[1, -1], .below, 0⟩), (1, ⟨[-1, 1], .atMost, 0⟩)] x :=
  infeasible (by decide +kernel)

open Linear in
def program : List (ℤ × Row) :=
  [(1, ⟨[2, 1], .atMost, 4⟩), (1, ⟨[1, 2], .atMost, 3⟩), (0, ⟨[-1], .atMost, 0⟩),
   (0, ⟨[0, -1], .atMost, 0⟩)]

open Linear in
/-- The largest `x + y` with `2 x + y ≤ 4`, `x + 2 y ≤ 3`, `0 ≤ x`, and `0 ≤ y`
is `7 / 3`, at `(5 / 3, 2 / 3)`. -/
theorem programOptimum :
    IsGreatest {z : ℝ | ∃ x : ℕ → ℝ, Feasible program x ∧ dot [1, 1] x = z}
      ((sumBounds program : ℝ) / ((3 : ℤ) : ℝ)) :=
  optimal (numerators := [5, 2]) (e := 3) (by decide +kernel)

/-- Motzkin's polynomial `x⁴ y² + x² y⁴ - 3 x² y² + 1`, which is no sum of
squares of polynomials. -/
def motzkin : Sparse := [(1, [4, 2]), (1, [2, 4]), (-3, [2, 2]), (1, [])]

def motzkinSquares : List Square :=
  [⟨4, [(1, [2, 1]), (-1, [0, 1])], one⟩, ⟨4, [(1, [1, 2]), (-1, [1])], one⟩,
   ⟨4, [(1, [2, 2]), (-1, [])], one⟩, ⟨1, [(1, [3, 1]), (-1, [1, 3])], one⟩,
   ⟨3, [(1, [3, 1]), (1, [1, 3]), (-2, [1, 1])], one⟩]

/-- Times `x² + y² + 1` it is a sum of squares, so it is nonnegative. -/
theorem motzkin_nonneg (v : ℕ → ℝ) : 0 ≤ value v motzkin := by
  have h : checkSquares 4 (times [(1, [2]), (1, [0, 2]), (1, [])] motzkin)
      motzkinSquares = true := by
    decide +kernel
  refine nonnegativeWithMultiplier h ?_ ?_
  · intro s mem
    have plain : s.factor = one := by
      simp only [motzkinSquares, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [plain, value_one]
    exact zero_le_one
  · have e : value v [(1, [2]), (1, [0, 2]), (1, [])] = v 0 ^ 2 + v 1 ^ 2 + 1 := by
      simp only [value, monomialValue, Int.cast_one, zero_add]
      ring
    rw [e]
    positivity

/-! ### Fractions and divisors -/

/-- `1 / (x³ - x) = -1 / x + 1 / (2 (x - 1)) + 1 / (2 (x + 1))`. -/
theorem partialFractionsCheck : checkPartialFractions 2 [(1, [])] [(1, [3]), (-1, [1])]
    [⟨[(-1, [])], [(1, [1])], [(2, [2]), (-2, [])]⟩,
     ⟨[(1, [])], [(2, [1]), (-2, [])], [(1, [2]), (1, [1])]⟩,
     ⟨[(1, [])], [(2, [1]), (2, [])], [(1, [2]), (-1, [1])]⟩] = true := by decide +kernel

/-- The greatest common divisor of `x² - 1` and `x³ - 1` is `x - 1`. -/
theorem gcdCheck : checkGcd [(1, [2]), (-1, [])] [(1, [3]), (-1, [])] [(1, [1]), (-1, [])]
    ⟨1, 1, 1, [(1, [1]), (1, [])], [(1, [2]), (1, [1]), (1, [])], [(-1, [1])], [(1, [])]⟩ =
      true := by decide +kernel

/-! ### Primes -/

open Primality in
/-- From small primes up to Mersenne's `2 ^ 127 - 1`. -/
def mersenneSteps : List Step :=
  [.pocklington 3 [],
   .pocklington 73 [⟨3, 1, 8, 2⟩],
   .pocklington 19 [⟨3, 1, 2, 2⟩],
   .pocklington 174763 [⟨73, 0, 2394, 3⟩, ⟨19, 0, 9198, 2⟩],
   .pocklington 699053 [⟨174763, 0, 4, 2⟩],
   .pocklington 77158673929 [⟨699053, 0, 110376, 3⟩],
   .pocklington 5 [⟨2, 1, 1, 2⟩],
   .pocklington 11 [⟨5, 0, 2, 2⟩],
   .pocklington 23 [⟨11, 0, 2, 2⟩],
   .pocklington 7 [⟨3, 0, 2, 2⟩],
   .pocklington 1289 [⟨23, 0, 56, 2⟩, ⟨7, 0, 184, 2⟩],
   .pocklington 649657 [⟨1289, 0, 504, 3⟩],
   .pocklington 92737 [⟨23, 0, 4032, 3⟩, ⟨7, 0, 13248, 2⟩, ⟨3, 1, 10304, 2⟩],
   .pocklington 170141183460469231731687303715884105727
     [⟨77158673929, 0, 2205081746441495815869431694, 3⟩,
      ⟨649657, 0, 261893866240907481535159790036718, 3⟩,
      ⟨92737, 0, 1834663440271620084019186556777598, 3⟩]]

open Primality in
theorem mersenne127 : Nat.Prime 170141183460469231731687303715884105727 := by
  have h : checkSteps [2] mersenneSteps = true := by decide +kernel
  have all := prime_of_steps h
  exact all (.pocklington 170141183460469231731687303715884105727
     [⟨77158673929, 0, 2205081746441495815869431694, 3⟩,
      ⟨649657, 0, 261893866240907481535159790036718, 3⟩,
      ⟨92737, 0, 1834663440271620084019186556777598, 3⟩]) (by simp [mersenneSteps])

open Primality in
/-- The factored part `2 * 257 * 65537` of `p - 1` is below the square root of
`p`, so the test with the cube root is needed. -/
theorem primeByCubeRoot : Nat.Prime 788021398765975766323 := by
  have h : checkSteps [2] [.pocklington 65537 [⟨2, 15, 1, 3⟩], .pocklington 257 [⟨2, 7, 1, 3⟩],
      .cubeRoot 788021398765975766323
        [⟨65537, 0, 12024068827776306, 2⟩, ⟨257, 0, 3066231123603018546, 2⟩,
         ⟨2, 0, 394010699382987883161, 2⟩] 9559100] = true := by decide +kernel
  have last := prime_of_steps h _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact last

open Primality in
/-- Fermat's number `2 ^ 128 + 1` isn't prime, by the base 3, which is Pépin's
test and names no factor. -/
theorem fermatSeven : ¬Nat.Prime (2 ^ 128 + 1) :=
  not_prime_of_strongWitness (b := 3) (s := 128) (d := 1) (by decide +kernel)

/-! ### Real roots -/

/-- `x³ - 3 x + 1`, with the remainders of Sturm's chain. -/
def cubic : Univariate := [1, -3, 0, 1]

def cubicSteps : List RealRoots.Division :=
  [⟨[-1, 2], 3, 3, [0, -1]⟩, ⟨[1], 4, 9, [-3, -6]⟩, ⟨[], 1, 1, [1, -2]⟩]

theorem cubicRoots : (Univariate.polynomial ℝ cubic).roots.toFinset.card = 3 :=
  RealRoots.allRoots (steps := cubicSteps) (left := -1) (right := 1) (m := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The root near 0.347 is between `1 / 3` and `1 / 2`. -/
theorem cubicRootIsolated :
    ∃! x, x ∈ Set.Icc (((1 : ℤ) : ℝ) / ((3 : ℤ) : ℝ)) (((1 : ℤ) : ℝ) / ((2 : ℤ) : ℝ)) ∧
      (Univariate.polynomial ℝ cubic).eval x = 0 :=
  RealRoots.isolated (steps := cubicSteps) (by decide +kernel)

/-- `x⁵ - x - 1`, whose root has no radicals. -/
theorem quinticRoot : RealRoots.checkCount [-1, -1, 0, 0, 0, 1]
    [⟨[5, 4], 5, 1, [0, -1]⟩, ⟨[-1], 256, 2869, [625, -500, 400, -320]⟩, ⟨[], 1, 1, [5, 4]⟩]
    1 1 3 2 1 = true := by decide +kernel

/-- A double root counts once: `(x - 1)² (x + 2)`. -/
theorem doubleRoot : RealRoots.checkCount [2, -3, 0, 1]
    [⟨[-1, 1], 3, 6, [0, -1]⟩, ⟨[], 1, 1, [-3, -3]⟩] (-3) 1 2 1 2 = true := by decide +kernel

/-- No roots: `x² + 1`. -/
theorem noRoot : RealRoots.checkCount [1, 0, 1] [⟨[-1], 2, 2, [0, -1]⟩, ⟨[], 1, 1, [0, 2]⟩]
    (-5) 1 5 1 0 = true := by decide +kernel

/-! ### Derivatives -/

/-- The functions `x` and `exp x`, and their derivatives. -/
noncomputable def functions : ℕ → ℝ → ℝ
  | 0 => fun x => x
  | 1 => Real.exp
  | _ => fun _ => 0

def rules : List Sparse := [[(1, [])], [(1, [0, 1])]]

theorem functions_hasDerivAt (x : ℝ) : ∀ i,
    HasDerivAt (functions i) (value (fun j => functions j x) (rules.getD i [])) x
  | 0 => by
    have e : value (fun j => functions j x) (rules.getD 0 []) = 1 := by
      simp [rules, value, monomialValue]
    rw [e]
    exact hasDerivAt_id x
  | 1 => by
    have e : value (fun j => functions j x) (rules.getD 1 []) = Real.exp x := by
      simp [rules, value, monomialValue, functions]
    rw [e]
    exact Real.hasDerivAt_exp x
  | i + 2 => by
    have e : value (fun j => functions j x) (rules.getD (i + 2) []) = 0 := by
      simp [rules, value]
    rw [e]
    exact hasDerivAt_const x 0

/-- `(x - 1) exp x` is an antiderivative of `x exp x`. -/
theorem antiderivativeExample (x : ℝ) :
    HasDerivAt (fun y => value (fun i => functions i y) [(1, [1, 1]), (-1, [0, 1])] /
      ((1 : ℤ) : ℝ)) (value (fun i => functions i x) [(1, [1, 1])] / ((1 : ℤ) : ℝ)) x :=
  antiderivative (rules := rules) (relations := []) (d := 1) (by decide +kernel)
    (functions_hasDerivAt x) (fun _ mem => absurd mem List.not_mem_nil)

/-- `y = x exp x` solves `y'' - 2 y' + y = 0`. -/
theorem differentialEquationExample : checkSolution rules
    [([(1, [1, 1])], 0), ([(1, [1, 1])], 1), ([(1, [1, 1])], 2)]
    [(1, [0, 0, 1]), (-2, [0, 1]), (1, [1])] 1 [] = true := by decide +kernel

/-! ### Recurrences -/

/-- `Σ k k! = n! - 1`. -/
theorem factorialSum (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℤ) * (k.factorial : ℤ) = (n.factorial : ℤ) - 1 := by
  have h := Recurrences.telescopingSum (f := fun k => (k : ℤ) * (k.factorial : ℤ))
    (F := fun k => (k.factorial : ℤ)) (Nat.zero_le n) (fun k _ _ => by
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring)
  rw [← Nat.Ico_zero_eq_range, h, Nat.factorial_zero, Nat.cast_one]

/-- `n 2ⁿ` satisfies `y (n + 2) - 4 y (n + 1) + 4 y n = 0`. -/
theorem linearRecurrence : Recurrences.Satisfies 2 0
    (fun i _ => if i = 0 then 4 else if i = 1 then -4 else 1) (fun _ => 0)
    (fun n : ℕ => (n : ℤ) * 2 ^ n) := by
  intro n _
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  change (0 : ℤ) + 4 * (((n + 0 : ℕ) : ℤ) * 2 ^ (n + 0)) +
    -4 * (((n + 1 : ℕ) : ℤ) * 2 ^ (n + 1)) + 1 * (((n + 2 : ℕ) : ℤ) * 2 ^ (n + 2)) = 0
  push_cast
  ring

/-- `n aⁿ` satisfies `y (n + 2) - 2 a y (n + 1) + a² y n = 0`, for every `a`. -/
theorem parametricRecurrence (a : ℂ) : Recurrences.Satisfies 2 0
    (fun i n => value (atFirst (fun _ => a) (n : ℂ))
      (([[(1, [0, 2])], [(-2, [0, 1])], [(1, [])]] : List Sparse).getD i []))
    (fun _ => 0) (fun n : ℕ => value (atFirst (fun _ => a) (n : ℂ)) [(1, [1])] * a ^ n) :=
  Recurrences.hypergeometricSolution (w := fun _ => a) (t := fun n => a ^ n)
    (num := [(1, [0, 1])]) (den := [(1, [])])
    (by decide +kernel) rfl
    (fun n _ => by
      simp only [value, monomialValue, atFirst, Int.cast_one]
      ring)
    (fun n _ => by
      simp only [value, monomialValue]
      norm_num)

/-! ### Matrices -/

/-- `[[5, 4], [-1, 1]]` is one Jordan block for the eigenvalue 3. -/
theorem jordanCheck : Matrices.checkProducts 2 1 [[5, 4], [-1, 1]] [[2, 1], [-1, 0]] 1
    [[2, 1], [-1, 0]] [[3, 1], [0, 3]] = true := by decide +kernel

theorem jordanInverse : Matrices.checkInverse 2 [[2, 1], [-1, 0]] [[0, -1], [1, 2]] (1 * 1) =
    true := by decide +kernel

theorem jordanExponential (t : ℝ) :
    NormedSpace.exp (t • (Matrices.matrix 2 [[5, 4], [-1, 1]] 1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Matrices.matrix 2 [[2, 1], [-1, 0]] 1 *
        NormedSpace.exp (t • (Matrices.matrix 2 [[3, 1], [0, 3]] 1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        Matrices.matrix 2 [[0, -1], [1, 2]] 1 :=
  Matrices.exp_similar
    (Matrices.intertwines one_ne_zero one_ne_zero one_ne_zero jordanCheck)
    (Matrices.inverse one_ne_zero one_ne_zero jordanInverse) t

/-! ### Satisfiability -/

open Satisfiability in
/-- Three pigeons in two holes: variable `2 i + j` says that pigeon `i` is
in hole `j`. -/
def pigeons : List Clause :=
  [[(0, true), (1, true)], [(2, true), (3, true)], [(4, true), (5, true)],
   [(0, false), (2, false)], [(0, false), (4, false)], [(2, false), (4, false)],
   [(1, false), (3, false)], [(1, false), (5, false)], [(3, false), (5, false)]]

open Satisfiability in
theorem pigeons_unsatisfiable : Unsatisfiable pigeons :=
  unsatisfiable (steps := [.add 10 [(0, false)] [4, 2, 5, 3, 7, 9],
    .add 11 [] [10, 1, 7, 2, 6, 3, 8]]) (by decide +kernel)
end Verin.Replay.Certificates
