module
public import Verin.Certificates.Derivatives
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Topology.Order.Compact

/-! Solutions of differential equations by substitution, and when a linear
equation has no other one.

An equation is a polynomial in jets. A jet `(F, k)` is the derivative of order `k` of the
function that `F` denotes; `(x, 0)` is the independent variable itself, and
the coefficients of the equation are jets of order zero too. Systems need
nothing more: their unknowns are different `F`. -/
@[expose] public section
namespace Verin.Certificates
open Sparse

/-- The polynomials that the jets are, after differentiation. -/
def jetPolynomials (rules : List Sparse) : List (Sparse × ℕ) → List Sparse
  | [] => []
  | (F, k) :: jets => deriveTimes rules k F :: jetPolynomials rules jets

/-- No term has an exponent for the variable `n` or a later one. -/
def variablesBelow (n : ℕ) : Sparse → Bool
  | [] => true
  | (_, s) :: p => Nat.ble s.length n && variablesBelow n p

/-- The equation, with the jets in place of its variables, is in the
ideal of the relations. Each variable must have a jet: one without would
count as zero. -/
def checkSolution (rules : List Sparse) (jets : List (Sparse × ℕ)) (equation : Sparse) (d : ℤ)
    (relations : List (Sparse × Sparse)) : Bool :=
  variablesBelow jets.length equation &&
    checkMembership d (compose (jetPolynomials rules jets) equation) relations

theorem jetPolynomials_getD (rules : List Sparse) : ∀ (jets : List (Sparse × ℕ)) (i : ℕ),
    (jetPolynomials rules jets).getD i [] =
      deriveTimes rules (jets.getD i ([], 0)).2 (jets.getD i ([], 0)).1
  | [], _ => rfl
  | (F, k) :: jets, 0 => rfl
  | (F, k) :: jets, i + 1 => by
    simp only [jetPolynomials, List.getD_cons_succ]
    exact jetPolynomials_getD rules jets i

section
variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedCommRing A] [NormedAlgebra 𝕜 A]
  [IsDomain A] [CharZero A] {rules : List Sparse} {jets : List (Sparse × ℕ)} {equation : Sparse}
  {d : ℤ} {relations : List (Sparse × Sparse)} {u : ℕ → 𝕜 → A} {S : Set 𝕜}

/-- **A solution on an open set.** The derivatives in the conclusion are
Mathlib's, of the functions themselves. -/
theorem solution (h : checkSolution rules jets equation d relations = true) (isOpen : IsOpen S)
    (derivatives : ∀ x ∈ S, ∀ i,
      HasDerivAt (u i) (value (fun j => u j x) (rules.getD i [])) x)
    (related : ∀ x ∈ S, ∀ row ∈ relations, value (fun i => u i x) row.2 = 0) :
    ∀ x ∈ S, value (fun i => iteratedDeriv (jets.getD i ([], 0)).2
      (fun y => value (fun j => u j y) (jets.getD i ([], 0)).1) x) equation = 0 := by
  intro x hx
  simp only [checkSolution, Bool.and_eq_true] at h
  have zero := vanishes (fun i => u i x) h.2 (related x hx)
  rw [value_compose] at zero
  have same : (fun i => iteratedDeriv (jets.getD i ([], 0)).2
      (fun y => value (fun j => u j y) (jets.getD i ([], 0)).1) x) =
      fun i => value (fun j => u j x) ((jetPolynomials rules jets).getD i []) := by
    funext i
    rw [iteratedDeriv_value isOpen derivatives _ _ x hx, jetPolynomials_getD]
  rw [same]
  exact zero
end

/-! ### Uniqueness for linear equations -/

section
open Set NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two solutions that agree at one point agree on the interval, when on
each smaller closed interval the right side has a Lipschitz constant. -/
theorem unique_of_local_bounds {v : ℝ → E → E} {f g : ℝ → E} {a b t₀ : ℝ}
    (bounds : ∀ c d, a < c → d < b → ∃ K : ℝ≥0, ∀ t ∈ Icc c d, LipschitzWith K (v t))
    (ht : t₀ ∈ Ioo a b) (hf : ∀ t ∈ Ioo a b, HasDerivAt f (v t (f t)) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (v t (g t)) t) (start : f t₀ = g t₀) :
    EqOn f g (Ioo a b) := by
  intro t inside
  obtain ⟨c, hac, hc⟩ := exists_between (lt_min ht.1 inside.1)
  obtain ⟨d, hd, hdb⟩ := exists_between (max_lt ht.2 inside.2)
  obtain ⟨K, lipschitz⟩ := bounds c d hac hdb
  have smaller : Ioo c d ⊆ Ioo a b := Ioo_subset_Ioo hac.le hdb.le
  exact ODE_solution_unique_of_mem_Ioo (K := K) (s := fun _ => univ)
    (fun s hs => (lipschitz s (Ioo_subset_Icc_self hs)).lipschitzOnWith)
    (⟨(lt_min_iff.mp hc).1, (max_lt_iff.mp hd).1⟩ : t₀ ∈ Ioo c d)
    (fun s hs => ⟨hf s (smaller hs), mem_univ _⟩) (fun s hs => ⟨hg s (smaller hs), mem_univ _⟩)
    start (⟨(lt_min_iff.mp hc).2, (max_lt_iff.mp hd).2⟩ : t ∈ Ioo c d)

/-- **A linear system** `f' = M t f + r t` with continuous `M` has at most
one solution with a given value at one point, on the whole interval. -/
theorem linearSystem_unique {M : ℝ → E →L[ℝ] E} {r f g : ℝ → E} {a b t₀ : ℝ}
    (continuous : ContinuousOn M (Ioo a b)) (ht : t₀ ∈ Ioo a b)
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (M t (f t) + r t) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (M t (g t) + r t) t) (start : f t₀ = g t₀) :
    EqOn f g (Ioo a b) := by
  refine unique_of_local_bounds (v := fun t y => M t y + r t) ?_ ht hf hg start
  intro c d hc hd
  have inside : Icc c d ⊆ Ioo a b := fun t h => ⟨hc.trans_le h.1, h.2.trans_lt hd⟩
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous.mono inside)
  refine ⟨C.toNNReal, fun t h => LipschitzWith.of_dist_le_mul fun y z => ?_⟩
  have le : C ≤ (C.toNNReal : ℝ) := Real.le_coe_toNNReal C
  change dist (M t y + r t) (M t z + r t) ≤ _
  rw [dist_add_right, dist_eq_norm, dist_eq_norm, ← (M t).map_sub]
  exact (M t).le_of_opNorm_le ((bound t h).trans le) (y - z)

/-- The vector field of the linear equation `y⁽ⁿ⁾ = Σ pᵢ y⁽ⁱ⁾ + r`. -/
def companion {n : ℕ} (p : Fin n → ℝ → ℝ) (r : ℝ → ℝ) (t : ℝ) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if h : (i : ℕ) + 1 < n then w ⟨(i : ℕ) + 1, h⟩ else ∑ j, p j t * w j + r t

theorem companion_next {n : ℕ} {p : Fin n → ℝ → ℝ} {r : ℝ → ℝ} {t : ℝ} {w : Fin n → ℝ}
    {i : Fin n} (h : (i : ℕ) + 1 < n) : companion p r t w i = w ⟨(i : ℕ) + 1, h⟩ := by
  unfold companion
  exact dite_eq_left h

theorem companion_last {n : ℕ} {p : Fin n → ℝ → ℝ} {r : ℝ → ℝ} {t : ℝ} {w : Fin n → ℝ}
    {i : Fin n} (h : ¬(i : ℕ) + 1 < n) : companion p r t w i = ∑ j, p j t * w j + r t := by
  unfold companion
  exact dite_eq_right h

theorem companion_lipschitz {n : ℕ} {p : Fin n → ℝ → ℝ} {r : ℝ → ℝ} {t : ℝ} {C : ℝ}
    (hC : 0 ≤ C) (bound : ∑ j, |p j t| ≤ C) (w z : Fin n → ℝ) :
    dist (companion p r t w) (companion p r t z) ≤ (1 + C) * dist w z := by
  have nonneg : 0 ≤ dist w z := dist_nonneg
  refine (dist_pi_le_iff (mul_nonneg (by linarith) nonneg)).mpr fun i => ?_
  by_cases h : (i : ℕ) + 1 < n
  · rw [companion_next h, companion_next h]
    calc dist (w ⟨(i : ℕ) + 1, h⟩) (z ⟨(i : ℕ) + 1, h⟩) ≤ dist w z := dist_le_pi_dist w z _
      _ ≤ (1 + C) * dist w z := by nlinarith [mul_nonneg hC nonneg]
  · rw [companion_last h, companion_last h, dist_add_right, Real.dist_eq,
      ← Finset.sum_sub_distrib]
    calc |∑ j, (p j t * w j - p j t * z j)| ≤ ∑ j, |p j t * w j - p j t * z j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |p j t| * dist w z := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← mul_sub, abs_mul, ← Real.dist_eq]
        exact mul_le_mul_of_nonneg_left (dist_le_pi_dist w z j) (abs_nonneg _)
      _ = (∑ j, |p j t|) * dist w z := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + C) * dist w z := mul_le_mul_of_nonneg_right (by linarith) nonneg

/-- **A linear equation of order `n`** with leading coefficient one and
continuous coefficients: a solution is fixed by its value and its first `n - 1`
derivatives at one point. `y i` and `z i` are the derivatives of order `i`.

At a zero of the leading coefficient nothing like this holds: `x y' = y` has
all `c x` with the value zero at zero. -/
theorem linearEquation_unique {n : ℕ} {p : Fin n → ℝ → ℝ} {r : ℝ → ℝ} {y z : ℕ → ℝ → ℝ}
    {a b t₀ : ℝ} (continuous : ∀ i, ContinuousOn (p i) (Ioo a b)) (ht : t₀ ∈ Ioo a b)
    (hy : ∀ t ∈ Ioo a b, ∀ i < n, HasDerivAt (y i) (y (i + 1) t) t)
    (hz : ∀ t ∈ Ioo a b, ∀ i < n, HasDerivAt (z i) (z (i + 1) t) t)
    (solves : ∀ t ∈ Ioo a b, y n t = ∑ j : Fin n, p j t * y j t + r t)
    (solves' : ∀ t ∈ Ioo a b, z n t = ∑ j : Fin n, p j t * z j t + r t)
    (start : ∀ i < n, y i t₀ = z i t₀) :
    ∀ i < n, EqOn (y i) (z i) (Ioo a b) := by
  have inField : ∀ q : ℕ → ℝ → ℝ, (∀ t ∈ Ioo a b, ∀ i < n, HasDerivAt (q i) (q (i + 1) t) t) →
      (∀ t ∈ Ioo a b, q n t = ∑ j : Fin n, p j t * q j t + r t) → ∀ t ∈ Ioo a b,
      HasDerivAt (fun s (i : Fin n) => q i s) (companion p r t (fun i : Fin n => q i t)) t := by
    intro q hq solved t inside
    rw [hasDerivAt_pi]
    intro i
    have derivative := hq t inside i i.isLt
    by_cases next : (i : ℕ) + 1 < n
    · rw [companion_next next]
      exact derivative
    · have top : (i : ℕ) + 1 = n := by
        have := i.isLt
        omega
      have value : companion p r t (fun i : Fin n => q i t) i = q ((i : ℕ) + 1) t := by
        rw [companion_last next, top]
        exact (solved t inside).symm
      rw [value]
      exact derivative
  have bounds : ∀ c d, a < c → d < b →
      ∃ K : ℝ≥0, ∀ t ∈ Icc c d, LipschitzWith K (companion p r t) := by
    intro c d hc hd
    have inside : Icc c d ⊆ Ioo a b := fun t h => ⟨hc.trans_le h.1, h.2.trans_lt hd⟩
    have sum : ContinuousOn (fun t => ∑ j, |p j t|) (Icc c d) :=
      continuousOn_finsetSum _ fun j _ => ((continuous j).mono inside).abs
    obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn sum
    refine ⟨1 + C.toNNReal, fun t h => LipschitzWith.of_dist_le_mul fun w w' => ?_⟩
    have le : ∑ j, |p j t| ≤ (C.toNNReal : ℝ) :=
      (Real.le_norm_self _).trans ((bound t h).trans (Real.le_coe_toNNReal C))
    rw [NNReal.coe_add, NNReal.coe_one]
    exact companion_lipschitz C.toNNReal.coe_nonneg le w w'
  have agree := unique_of_local_bounds (v := companion p r) (f := fun s (i : Fin n) => y i s)
    (g := fun s (i : Fin n) => z i s) bounds ht (inField y hy solves) (inField z hz solves')
    (funext fun i : Fin n => start i i.isLt)
  intro i hi t inside
  exact congrFun (agree inside) ⟨i, hi⟩
end
end Verin.Certificates
