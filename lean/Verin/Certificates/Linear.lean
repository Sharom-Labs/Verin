module
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! Linear inequalities: infeasibility by a Farkas vector, the bound of a
linear program by a dual solution, and the optimum by both solutions.

All numbers of a certificate are integers: a row is multiplied by its common
denominator, and so is the vector of multipliers. The theorems hold over
every ordered field, so a system without rational solutions has no real ones.
Points are functions on `ℕ`; the variables that no row mentions are free. -/
@[expose] public section
namespace Verin.Certificates.Linear

inductive Comparison
  | atMost
  | below
  | equal

/-- `coefficients · x` compared with `bound`. -/
structure Row where
  coefficients : List ℤ
  comparison : Comparison
  bound : ℤ

/-- `y * s + t`. -/
def addScaled : List ℤ → ℤ → List ℤ → List ℤ
  | [], _, t => t
  | a :: s, y, [] => y * a :: addScaled s y []
  | a :: s, y, b :: t => (y * a + b) :: addScaled s y t

def allZero : List ℤ → Bool
  | [] => true
  | a :: s => decide (a = 0) && allZero s

/-- A multiplier of an inequality is nonnegative; that of an equation is free. -/
def signAllowed (y : ℤ) (row : Row) : Bool :=
  match row.comparison with
  | .atMost => decide (0 ≤ y)
  | .below => decide (0 ≤ y)
  | .equal => true

def usesStrict (y : ℤ) (row : Row) : Bool :=
  match row.comparison with
  | .atMost => false
  | .below => decide (0 < y)
  | .equal => false

def signsAllowed : List (ℤ × Row) → Bool
  | [] => true
  | (y, row) :: rows => signAllowed y row && signsAllowed rows

def anyStrict : List (ℤ × Row) → Bool
  | [] => false
  | (y, row) :: rows => usesStrict y row || anyStrict rows

def sumCoefficients : List (ℤ × Row) → List ℤ
  | [] => []
  | (y, row) :: rows => addScaled row.coefficients y (sumCoefficients rows)

def sumBounds : List (ℤ × Row) → ℤ
  | [] => 0
  | (y, row) :: rows => y * row.bound + sumBounds rows

/-- The combination reads `0 < 0`, `0 ≤ -1`, or worse. -/
def checkInfeasible (rows : List (ℤ × Row)) : Bool :=
  signsAllowed rows && allZero (sumCoefficients rows) &&
    (decide (sumBounds rows < 0) || (anyStrict rows && decide (sumBounds rows ≤ 0)))

/-- The combination is `d` times the objective, `0 < d`. -/
def checkDual (d : ℤ) (objective : List ℤ) (rows : List (ℤ × Row)) : Bool :=
  decide (0 < d) && signsAllowed rows &&
    allZero (addScaled objective (-d) (sumCoefficients rows))

def dotInteger : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: s, x :: point => a * x + dotInteger s point

/-- Whether the point `numerators / e` is in the row. -/
def holdsAt (numerators : List ℤ) (e : ℤ) (row : Row) : Bool :=
  match row.comparison with
  | .atMost => decide (dotInteger row.coefficients numerators ≤ row.bound * e)
  | .below => decide (dotInteger row.coefficients numerators < row.bound * e)
  | .equal => decide (dotInteger row.coefficients numerators = row.bound * e)

def allHoldAt (numerators : List ℤ) (e : ℤ) : List (ℤ × Row) → Bool
  | [] => true
  | (_, row) :: rows => holdsAt numerators e row && allHoldAt numerators e rows

/-- A feasible point and a dual solution with the same value. -/
def checkOptimal (d : ℤ) (objective : List ℤ) (rows : List (ℤ × Row)) (numerators : List ℤ)
    (e : ℤ) : Bool :=
  checkDual d objective rows && decide (0 < e) && allHoldAt numerators e rows &&
    decide (dotInteger objective numerators * d = sumBounds rows * e)

/-- A direction that keeps each row: no left side of an inequality grows. -/
def keeps (direction : List ℤ) (row : Row) : Bool :=
  match row.comparison with
  | .atMost => decide (dotInteger row.coefficients direction ≤ 0)
  | .below => decide (dotInteger row.coefficients direction ≤ 0)
  | .equal => decide (dotInteger row.coefficients direction = 0)

def allKeep (direction : List ℤ) : List (ℤ × Row) → Bool
  | [] => true
  | (_, row) :: rows => keeps direction row && allKeep direction rows

/-- A feasible point, and a direction that stays feasible and improves. -/
def checkUnbounded (objective : List ℤ) (rows : List (ℤ × Row)) (numerators : List ℤ) (e : ℤ)
    (direction : List ℤ) : Bool :=
  decide (0 < e) && allHoldAt numerators e rows && allKeep direction rows &&
    decide (0 < dotInteger objective direction)

section
variable {K : Type*} [Field K]

def dot : List ℤ → (ℕ → K) → K
  | [], _ => 0
  | a :: s, x => (a : K) * x 0 + dot s (fun i => x (i + 1))

theorem dot_addScaled : ∀ (s : List ℤ) (y : ℤ) (t : List ℤ) (x : ℕ → K),
    dot (addScaled s y t) x = (y : K) * dot s x + dot t x
  | [], y, t, x => by simp only [addScaled, dot, mul_zero, zero_add]
  | a :: s, y, [], x => by
    simp only [addScaled, dot, dot_addScaled s, Int.cast_mul]
    ring
  | a :: s, y, b :: t, x => by
    simp only [addScaled, dot, dot_addScaled s, Int.cast_mul, Int.cast_add]
    ring

theorem dot_allZero : ∀ (s : List ℤ) (x : ℕ → K), allZero s = true → dot s x = 0
  | [], _, _ => rfl
  | a :: s, x, h => by
    simp only [allZero, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [dot, h.1, Int.cast_zero, zero_mul, zero_add]
    exact dot_allZero s _ h.2

/-- The point with the coordinates `numerators / e`, and zero beyond them. -/
def point (numerators : List ℤ) (e : ℤ) : ℕ → K :=
  fun i => ((numerators.getD i 0 : ℤ) : K) / (e : K)

theorem dot_zero : ∀ (s : List ℤ) (x : ℕ → K), (∀ i, x i = 0) → dot s x = 0
  | [], _, _ => rfl
  | a :: s, x, h => by
    simp only [dot, h 0, mul_zero, zero_add]
    exact dot_zero s _ (fun i => h (i + 1))

theorem dot_point {e : ℤ} (he : (e : K) ≠ 0) : ∀ s numerators : List ℤ,
    dot s (point numerators e : ℕ → K) * (e : K) = (dotInteger s numerators : K)
  | [], _ => by simp only [dot, dotInteger, zero_mul, Int.cast_zero]
  | a :: s, [] => by
    have z := dot_zero (K := K) (a :: s) (point [] e) (fun i => by simp [point])
    rw [z]
    simp only [dotInteger, zero_mul, Int.cast_zero]
  | a :: s, b :: numerators => by
    have tail := dot_point he s numerators
    have shift : (fun i => (point (b :: numerators) e : ℕ → K) (i + 1)) = point numerators e := by
      funext i
      simp only [point, List.getD_cons_succ]
    have head : (point (b :: numerators) e : ℕ → K) 0 = (b : K) / (e : K) := by
      simp only [point, List.getD_cons_zero]
    have cancel : (b : K) / (e : K) * (e : K) = (b : K) := div_mul_cancel₀ _ he
    simp only [dot, dotInteger, shift, head, Int.cast_add, Int.cast_mul]
    linear_combination tail + (a : K) * cancel

end

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Row.Holds (row : Row) (x : ℕ → K) : Prop :=
  match row.comparison with
  | .atMost => dot row.coefficients x ≤ (row.bound : K)
  | .below => dot row.coefficients x < (row.bound : K)
  | .equal => dot row.coefficients x = (row.bound : K)

/-- All rows hold. The multipliers in the list don't matter here. -/
def Feasible (rows : List (ℤ × Row)) (x : ℕ → K) : Prop := ∀ entry ∈ rows, entry.2.Holds x

theorem scaled_le {y : ℤ} {row : Row} {x : ℕ → K} (allowed : signAllowed y row = true)
    (h : row.Holds x) : (y : K) * dot row.coefficients x ≤ (y : K) * (row.bound : K) := by
  obtain ⟨s, comparison, b⟩ := row
  cases comparison with
  | atMost =>
    have sign : (0 : ℤ) ≤ y := of_decide_eq_true allowed
    have le : dot s x ≤ (b : K) := h
    exact mul_le_mul_of_nonneg_left le (by exact_mod_cast sign)
  | below =>
    have sign : (0 : ℤ) ≤ y := of_decide_eq_true allowed
    have lt : dot s x < (b : K) := h
    exact mul_le_mul_of_nonneg_left lt.le (by exact_mod_cast sign)
  | equal =>
    have eq : dot s x = (b : K) := h
    exact (congrArg ((y : K) * ·) eq).le

theorem scaled_lt {y : ℤ} {row : Row} {x : ℕ → K} (strict : usesStrict y row = true)
    (h : row.Holds x) : (y : K) * dot row.coefficients x < (y : K) * (row.bound : K) := by
  obtain ⟨s, comparison, b⟩ := row
  cases comparison with
  | atMost => exact absurd strict Bool.false_ne_true
  | below =>
    have sign : (0 : ℤ) < y := of_decide_eq_true strict
    have lt : dot s x < (b : K) := h
    exact mul_lt_mul_of_pos_left lt (by exact_mod_cast sign)
  | equal => exact absurd strict Bool.false_ne_true

theorem sum_le (x : ℕ → K) : ∀ rows : List (ℤ × Row), signsAllowed rows = true →
    Feasible rows x → dot (sumCoefficients rows) x ≤ (sumBounds rows : K)
  | [], _, _ => by simp only [sumCoefficients, sumBounds, dot, Int.cast_zero, le_refl]
  | (y, row) :: rows, allowed, h => by
    simp only [signsAllowed, Bool.and_eq_true] at allowed
    have first := scaled_le allowed.1 (h (y, row) List.mem_cons_self)
    have rest := sum_le x rows allowed.2 (fun entry mem => h entry (List.mem_cons_of_mem _ mem))
    simp only [sumCoefficients, sumBounds, dot_addScaled, Int.cast_add, Int.cast_mul]
    exact add_le_add first rest

theorem sum_lt (x : ℕ → K) : ∀ rows : List (ℤ × Row), signsAllowed rows = true →
    anyStrict rows = true → Feasible rows x →
    dot (sumCoefficients rows) x < (sumBounds rows : K)
  | [], _, strict, _ => absurd strict Bool.false_ne_true
  | (y, row) :: rows, allowed, strict, h => by
    simp only [signsAllowed, Bool.and_eq_true] at allowed
    simp only [anyStrict, Bool.or_eq_true] at strict
    have here := h (y, row) List.mem_cons_self
    have tail : Feasible rows x := fun entry mem => h entry (List.mem_cons_of_mem _ mem)
    simp only [sumCoefficients, sumBounds, dot_addScaled, Int.cast_add, Int.cast_mul]
    rcases strict with now | later
    · exact add_lt_add_of_lt_of_le (scaled_lt now here) (sum_le x rows allowed.2 tail)
    · exact add_lt_add_of_le_of_lt (scaled_le allowed.1 here) (sum_lt x rows allowed.2 later tail)

/-- **Farkas certificate**, with strict inequalities and equations: no point
of any ordered field satisfies all rows. -/
theorem infeasible {rows : List (ℤ × Row)} (h : checkInfeasible rows = true) :
    ¬ ∃ x : ℕ → K, Feasible rows x := by
  rintro ⟨x, all⟩
  simp only [checkInfeasible, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨allowed, zero⟩, last⟩ := h
  have z : dot (sumCoefficients rows) x = 0 := dot_allZero _ x zero
  rcases last with negative | ⟨strict, le⟩
  · have a := sum_le x rows allowed all
    have b : (sumBounds rows : K) < 0 := by exact_mod_cast negative
    rw [z] at a
    exact absurd a (not_le.mpr b)
  · have a := sum_lt x rows allowed strict all
    have b : (sumBounds rows : K) ≤ 0 := by exact_mod_cast le
    rw [z] at a
    exact absurd a (not_lt.mpr b)

theorem dual_identity {d : ℤ} {objective : List ℤ} {rows : List (ℤ × Row)} (x : ℕ → K)
    (h : checkDual d objective rows = true) :
    0 < d ∧ signsAllowed rows = true ∧
      dot (sumCoefficients rows) x = (d : K) * dot objective x := by
  simp only [checkDual, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨positive, allowed⟩, zero⟩ := h
  refine ⟨positive, allowed, ?_⟩
  have z := dot_allZero _ x zero
  rw [dot_addScaled, Int.cast_neg] at z
  linear_combination z

/-- **Weak duality**: the dual solution bounds the objective at every
feasible point. -/
theorem dualBound {d : ℤ} {objective : List ℤ} {rows : List (ℤ × Row)}
    (h : checkDual d objective rows = true) {x : ℕ → K} (all : Feasible rows x) :
    dot objective x ≤ (sumBounds rows : K) / (d : K) := by
  obtain ⟨positive, allowed, identity⟩ := dual_identity x h
  have p : (0 : K) < (d : K) := by exact_mod_cast positive
  have le := sum_le x rows allowed all
  rw [identity] at le
  rw [le_div_iff₀ p, mul_comm]
  exact le

/-- With a strict inequality among the used rows the bound isn't reached. -/
theorem strictDualBound {d : ℤ} {objective : List ℤ} {rows : List (ℤ × Row)}
    (h : checkDual d objective rows = true) (strict : anyStrict rows = true) {x : ℕ → K}
    (all : Feasible rows x) : dot objective x < (sumBounds rows : K) / (d : K) := by
  obtain ⟨positive, allowed, identity⟩ := dual_identity x h
  have p : (0 : K) < (d : K) := by exact_mod_cast positive
  have lt := sum_lt x rows allowed strict all
  rw [identity] at lt
  rw [lt_div_iff₀ p, mul_comm]
  exact lt

theorem holdsAt_holds {numerators : List ℤ} {e : ℤ} (positive : 0 < e) {row : Row}
    (h : holdsAt numerators e row = true) : row.Holds (point numerators e : ℕ → K) := by
  have p : (0 : K) < (e : K) := by exact_mod_cast positive
  obtain ⟨s, comparison, b⟩ := row
  have value := dot_point p.ne' s numerators
  cases comparison with
  | atMost =>
    have le : dotInteger s numerators ≤ b * e := of_decide_eq_true h
    have cast : (dotInteger s numerators : K) ≤ (b : K) * (e : K) := by exact_mod_cast le
    rw [← value] at cast
    exact le_of_mul_le_mul_right cast p
  | below =>
    have lt : dotInteger s numerators < b * e := of_decide_eq_true h
    have cast : (dotInteger s numerators : K) < (b : K) * (e : K) := by exact_mod_cast lt
    rw [← value] at cast
    exact lt_of_mul_lt_mul_right cast p.le
  | equal =>
    have eq : dotInteger s numerators = b * e := of_decide_eq_true h
    have cast : (dotInteger s numerators : K) = (b : K) * (e : K) := by exact_mod_cast eq
    rw [← value] at cast
    exact mul_right_cancel₀ p.ne' cast

theorem feasible_point {numerators : List ℤ} {e : ℤ} (positive : 0 < e) :
    ∀ rows : List (ℤ × Row), allHoldAt numerators e rows = true →
      Feasible rows (point numerators e : ℕ → K)
  | [], _ => fun _ mem => absurd mem List.not_mem_nil
  | (y, row) :: rows, h => by
    simp only [allHoldAt, Bool.and_eq_true] at h
    intro entry mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact holdsAt_holds positive h.1
    · exact feasible_point positive rows h.2 entry mem

/-- **The optimum of a linear program**: the largest value of the objective
over the feasible points is reached, and is the given number. -/
theorem optimal {d e : ℤ} {objective numerators : List ℤ} {rows : List (ℤ × Row)}
    (h : checkOptimal d objective rows numerators e = true) :
    IsGreatest {z : K | ∃ x : ℕ → K, Feasible rows x ∧ dot objective x = z}
      ((sumBounds rows : K) / (d : K)) := by
  simp only [checkOptimal, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨dual, positive⟩, inside⟩, equal⟩ := h
  have pe : (0 : K) < (e : K) := by exact_mod_cast positive
  have pd : (0 : K) < (d : K) := by exact_mod_cast (dual_identity (K := K) (fun _ => 0) dual).1
  constructor
  · refine ⟨point numerators e, feasible_point positive rows inside, ?_⟩
    have value := dot_point pe.ne' objective numerators
    have cast : (dotInteger objective numerators : K) * (d : K) =
        (sumBounds rows : K) * (e : K) := by exact_mod_cast equal
    rw [eq_div_iff pd.ne']
    apply mul_right_cancel₀ pe.ne'
    rw [← value] at cast
    linear_combination cast
  · rintro z ⟨x, all, rfl⟩
    exact dualBound dual all

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem dot_line (t : K) : ∀ (s : List ℤ) (x direction : ℕ → K),
    dot s (fun i => x i + t * direction i) = dot s x + t * dot s direction
  | [], _, _ => by simp only [dot, mul_zero, add_zero]
  | a :: s, x, direction => by
    simp only [dot, dot_line t s (fun i => x (i + 1)) (fun i => direction (i + 1))]
    ring

theorem holds_along {row : Row} {x : ℕ → K} {direction : List ℤ} (start : row.Holds x)
    (h : keeps direction row = true) {t : K} (ht : 0 ≤ t) :
    row.Holds (fun i => x i + t * (point direction 1 : ℕ → K) i) := by
  obtain ⟨s, comparison, b⟩ := row
  have value := dot_point (K := K) (e := 1) (by rw [Int.cast_one]; exact one_ne_zero) s direction
  rw [Int.cast_one, mul_one] at value
  have line := dot_line t s x (point direction 1)
  rw [value] at line
  cases comparison with
  | atMost =>
    have le : dotInteger s direction ≤ 0 := of_decide_eq_true h
    have cast : (dotInteger s direction : K) ≤ 0 := by exact_mod_cast le
    have first : dot s x ≤ (b : K) := start
    change dot s _ ≤ (b : K)
    rw [line]
    linarith [mul_nonpos_of_nonneg_of_nonpos ht cast]
  | below =>
    have le : dotInteger s direction ≤ 0 := of_decide_eq_true h
    have cast : (dotInteger s direction : K) ≤ 0 := by exact_mod_cast le
    have first : dot s x < (b : K) := start
    change dot s _ < (b : K)
    rw [line]
    linarith [mul_nonpos_of_nonneg_of_nonpos ht cast]
  | equal =>
    have eq : dotInteger s direction = 0 := of_decide_eq_true h
    have first : dot s x = (b : K) := start
    change dot s _ = (b : K)
    rw [line, eq, Int.cast_zero, mul_zero, add_zero]
    exact first

theorem feasible_along {x : ℕ → K} {direction : List ℤ} {t : K} (ht : 0 ≤ t) :
    ∀ rows : List (ℤ × Row), Feasible rows x → allKeep direction rows = true →
      Feasible rows (fun i => x i + t * (point direction 1 : ℕ → K) i)
  | [], _, _ => fun _ mem => absurd mem List.not_mem_nil
  | (y, row) :: rows, all, h => by
    simp only [allKeep, Bool.and_eq_true] at h
    intro entry mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact holds_along (all (y, row) List.mem_cons_self) h.1 ht
    · exact feasible_along ht rows (fun other m => all other (List.mem_cons_of_mem _ m)) h.2
        entry mem

/-- **Unboundedness**: the objective has no upper bound on the feasible points. -/
theorem unbounded {objective numerators direction : List ℤ} {rows : List (ℤ × Row)} {e : ℤ}
    (h : checkUnbounded objective rows numerators e direction = true) :
    ¬ BddAbove {z : K | ∃ x : ℕ → K, Feasible rows x ∧ dot objective x = z} := by
  simp only [checkUnbounded, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨positive, inside⟩, along⟩, improves⟩ := h
  have start : Feasible rows (point numerators e : ℕ → K) := feasible_point positive rows inside
  have value := dot_point (K := K) (e := 1) (by rw [Int.cast_one]; exact one_ne_zero)
    objective direction
  rw [Int.cast_one, mul_one] at value
  have grows : (0 : K) < dot objective (point direction 1 : ℕ → K) := by
    rw [value]
    exact_mod_cast improves
  rintro ⟨bound, above⟩
  have le (t : K) (ht : 0 ≤ t) : dot objective (point numerators e : ℕ → K) +
      t * dot objective (point direction 1 : ℕ → K) ≤ bound := by
    rw [← dot_line]
    exact above ⟨_, feasible_along ht rows start along, rfl⟩
  have first := le 0 le_rfl
  rw [zero_mul, add_zero] at first
  have late := le ((bound - dot objective (point numerators e : ℕ → K) + 1) /
    dot objective (point direction 1 : ℕ → K)) (div_nonneg (by linarith) grows.le)
  rw [div_mul_cancel₀ _ grows.ne'] at late
  linarith
end
end Verin.Certificates.Linear
