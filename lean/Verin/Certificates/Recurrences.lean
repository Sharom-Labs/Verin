module
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Sums by telescoping, and solutions of linear recurrences.

The certificate of a sum is the antidifference: one identity
`F (k + 1) - F k = f k` between terms. It is needed only at the indices
summed over, so a pole of `F` outside of them does no harm, and one inside
can't be overlooked. The certificate of a solution is the recurrence with
the solution put in; that there is no other solution with the same initial
values follows where the leading coefficient doesn't vanish. -/
@[expose] public section
namespace Verin.Certificates.Recurrences
open Finset Filter Topology

section Telescoping
variable {G : Type*} [AddCommGroup G]

/-- **Telescoping**, with the identity at exactly the indices summed over. -/
theorem telescopingSum {f F : ℕ → G} {a n : ℕ} (le : a ≤ n)
    (step : ∀ k, a ≤ k → k < n → F (k + 1) - F k = f k) :
    ∑ k ∈ Ico a n, f k = F n - F a := by
  have each : ∑ k ∈ Ico a n, f k = ∑ k ∈ Ico a n, (F (k + 1) - F k) := by
    apply sum_congr rfl
    intro k hk
    exact (step k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2).symm
  rw [each, sum_Ico_sub F le]

/-- The same for the indices `a, …, b`. -/
theorem telescopingSumClosed {f F : ℕ → G} {a b : ℕ} (le : a ≤ b + 1)
    (step : ∀ k, a ≤ k → k ≤ b → F (k + 1) - F k = f k) :
    ∑ k ∈ Ico a (b + 1), f k = F (b + 1) - F a :=
  telescopingSum le fun k low high => step k low (Nat.lt_succ_iff.mp high)

/-- **An infinite sum by telescoping**: the partial sums converge. This is
the meaning of a sum that need not converge absolutely. -/
theorem telescopingLimit [TopologicalSpace G] [IsTopologicalAddGroup G] {f F : ℕ → G} {L : G}
    (step : ∀ k, F (k + 1) - F k = f k) (limit : Tendsto F atTop (𝓝 L)) :
    Tendsto (fun n => ∑ k ∈ range n, f k) atTop (𝓝 (L - F 0)) := by
  have partialSums : (fun n => ∑ k ∈ range n, f k) = fun n => F n - F 0 := by
    funext n
    rw [← sum_range_sub F n]
    exact sum_congr rfl fun k _ => (step k).symm
  rw [partialSums]
  exact limit.sub_const (F 0)

/-- With unconditional convergence known, it is the sum in Mathlib's sense. -/
theorem telescopingHasSum [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
    {f F : ℕ → G} {L : G} (step : ∀ k, F (k + 1) - F k = f k)
    (limit : Tendsto F atTop (𝓝 L)) (summable : Summable f) : HasSum f (L - F 0) := by
  have unique := tendsto_nhds_unique summable.hasSum.tendsto_sum_nat (telescopingLimit step limit)
  rw [← unique]
  exact summable.hasSum
end Telescoping

/-- **A product from its ratio.** Without a division nothing needs to be
different from zero. -/
theorem telescopingProduct {R : Type*} [CommMonoid R] {f P : ℕ → R} {a n : ℕ} (le : a ≤ n)
    (step : ∀ k, a ≤ k → k < n → P (k + 1) = P k * f k) :
    P n = P a * ∏ k ∈ Ico a n, f k := by
  induction n, le using Nat.le_induction with
  | base => rw [Ico_self, prod_empty, mul_one]
  | succ n le ih =>
    rw [step n le (Nat.lt_succ_self n), ih fun k low high => step k low (Nat.lt_succ_of_lt high),
      prod_Ico_succ_top le, mul_assoc]

section Ring
variable {R : Type*} [CommRing R]

/-- **Creative telescoping** (Zeilberger): an operator in `n` applied to the
summand is a difference in `k`. The sum satisfies the recurrence, with the
boundary terms as its right side. `p j` is the coefficient at the fixed `n`. -/
theorem creativeTelescoping (order count : ℕ) (p : ℕ → R) (term : ℕ → ℕ → R) (certificate : ℕ → R)
    (n : ℕ) (step : ∀ k < count, ∑ j ∈ range (order + 1), p j * term (n + j) k =
      certificate (k + 1) - certificate k) :
    ∑ j ∈ range (order + 1), p j * ∑ k ∈ range count, term (n + j) k =
      certificate count - certificate 0 := by
  simp only [mul_sum]
  rw [sum_comm, ← sum_range_sub certificate count]
  exact sum_congr rfl fun k hk => step k (mem_range.mp hk)

/-- `Σ aᵢ(n) y(n + i) = g(n)` for all `n` from `start` on. -/
def Satisfies (order start : ℕ) (a : ℕ → ℕ → R) (g y : ℕ → R) : Prop :=
  ∀ n, start ≤ n → ∑ i ∈ range (order + 1), a i n * y (n + i) = g n

variable {order start : ℕ} {a : ℕ → ℕ → R} {g h y z : ℕ → R}

theorem Satisfies.add (hy : Satisfies order start a g y) (hz : Satisfies order start a h z) :
    Satisfies order start a (fun n => g n + h n) (fun n => y n + z n) := by
  intro n hn
  simp only [mul_add, sum_add_distrib]
  rw [hy n hn, hz n hn]

theorem Satisfies.scale (c : R) (hy : Satisfies order start a g y) :
    Satisfies order start a (fun n => c * g n) (fun n => c * y n) := by
  intro n hn
  change ∑ i ∈ range (order + 1), a i n * (c * y (n + i)) = c * g n
  rw [← hy n hn, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem shiftedTerm {ratio term : ℕ → R}
    (step : ∀ n, start ≤ n → term (n + 1) = ratio n * term n) {n : ℕ} (hn : start ≤ n) :
    ∀ i, term (n + i) = (∏ j ∈ range i, ratio (n + j)) * term n
  | 0 => by rw [Nat.add_zero, prod_range_zero, one_mul]
  | i + 1 => by
    rw [← Nat.add_assoc, step (n + i) (by omega), shiftedTerm step hn i,
      prod_range_succ]
    ring

/-- **A hypergeometric solution by substitution.** `term` has the given
ratio; divided by it, the recurrence for `multiplier * term` is an identity
of rational functions in `n`, the one `identity` states. -/
theorem substitution {ratio term multiplier right : ℕ → R}
    (step : ∀ n, start ≤ n → term (n + 1) = ratio n * term n)
    (identity : ∀ n, start ≤ n → ∑ i ∈ range (order + 1),
      a i n * (multiplier (n + i) * ∏ j ∈ range i, ratio (n + j)) = right n) :
    Satisfies order start a (fun n => right n * term n) (fun n => multiplier n * term n) := by
  intro n hn
  change ∑ i ∈ range (order + 1), a i n * (multiplier (n + i) * term (n + i)) = right n * term n
  rw [← identity n hn, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [shiftedTerm step hn i]
  ring

/-- **Uniqueness.** At each index the recurrence determines the next value,
or the next value is given because the leading coefficient vanishes there. -/
theorem unique [NoZeroDivisors R] (hy : Satisfies order start a g y)
    (hz : Satisfies order start a g z)
    (initial : ∀ i < order, y (start + i) = z (start + i))
    (follows : ∀ n, start ≤ n → a order n ≠ 0 ∨ y (n + order) = z (n + order)) :
    ∀ n, start ≤ n → y n = z n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases early : n < start + order
    · have e := initial (n - start) (by omega)
      rwa [Nat.add_sub_cancel' hn] at e
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + order := ⟨n - order, by omega⟩
      have hm : start ≤ m := by omega
      rcases follows m hm with leading | given
      · have ey := hy m hm
        have ez := hz m hm
        rw [sum_range_succ] at ey ez
        have rest : ∑ i ∈ range order, a i m * y (m + i) =
            ∑ i ∈ range order, a i m * z (m + i) := by
          apply sum_congr rfl
          intro i hi
          have small := mem_range.mp hi
          rw [ih (m + i) (by omega) (by omega)]
        have equal : a order m * (y (m + order) - z (m + order)) = 0 := by
          linear_combination ey - ez - rest
        exact sub_eq_zero.mp ((mul_eq_zero.mp equal).resolve_left leading)
      · exact given

/-- **The solution of an initial value problem**: a sequence given by the
recurrence and its first values is the closed form that passes the check. -/
theorem closedForm [NoZeroDivisors R] {sequence formula : ℕ → R}
    (defined : Satisfies order start a g sequence) (checked : Satisfies order start a g formula)
    (initial : ∀ i < order, sequence (start + i) = formula (start + i))
    (leading : ∀ n, start ≤ n → a order n ≠ 0) : ∀ n, start ≤ n → sequence n = formula n :=
  unique defined checked initial fun n hn => .inl (leading n hn)
end Ring
end Verin.Certificates.Recurrences
