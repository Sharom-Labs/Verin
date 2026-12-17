module

public import Cedar.Rules.Powers

public section
namespace Cedar.Rules

theorem positiveSum (a : ℂ) (rest : List ℂ) (h : ∀ b ∈ a :: rest, 0 < b.re) :
    0 < (a :: rest).sum.re := by
  induction rest generalizing a with
  | nil => simpa using h a (by simp)
  | cons b bs step =>
    rw [List.sum_cons, Complex.add_re]
    exact add_pos (h a (by simp)) (step b (fun d hd => h d (by simp [hd])))

theorem mergeDomain (x : ℂ) (indices : List ℂ) (h : x ≠ 0 ∨ ∀ a ∈ indices, 0 < a.re) :
    (∀ a ∈ indices, PowerDefined x a) ∧ PowerDefined x indices.sum := by
  rcases h with hx | hall
  · exact ⟨fun _ _ => .inl hx, .inl hx⟩
  refine ⟨fun a ha => positiveDomain _ _ (hall a ha), ?_⟩
  cases indices with
  | nil => simp [PowerDefined]
  | cons a rest => exact positiveDomain _ _ (positiveSum a rest hall)

/-- Unlike the merge of positive indices, this requires a guard unless the
    output itself enforces it (see `retainedPole`). -/
theorem negativeMergeDomain (x : ℂ) (indices : List ℂ) (a : ℂ) (ha : a ∈ indices)
    (hn : a.re < 0) :
    (∀ b ∈ indices, PowerDefined x b) ↔ x ≠ 0 ∧ PowerDefined x indices.sum := by
  constructor
  · intro h
    have hx := (retainedPole x a hn).mp (h a ha)
    exact ⟨hx, .inl hx⟩
  · exact fun h _ _ => .inl h.1

theorem mergeList (x : ℂ) (indices : List ℂ)
    (h : x ≠ 0 ∨ ∀ a ∈ indices, 0 < a.re) :
    (indices.map (fun a => x ^ a)).prod = x ^ indices.sum := by
  induction indices with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, List.prod_cons, List.sum_cons]
    rcases h with hx | hall
    · rw [ih (.inl hx), mergePowers _ _ _ hx]
    have ha := hall a (by simp)
    have hr : ∀ b ∈ rest, 0 < b.re := fun b hb => hall b (by simp [hb])
    rw [ih (.inr hr)]
    cases rest with
    | nil => simp
    | cons b bs =>
      exact mergePositive _ _ _ ha (positiveSum b bs hr)

theorem integerDomain (x : ℂ) (n : ℤ) : PowerDefined x n ↔ x ≠ 0 ∨ 0 ≤ n := by
  simp [PowerDefined, le_iff_eq_or_lt, eq_comm]

/-- No new guard: either side is defined exactly when the other is. -/
theorem distributionDomain (xs : List ℂ) (n : ℤ) :
    PowerDefined xs.prod n ↔ ∀ x ∈ xs, PowerDefined x n := by
  simp only [integerDomain]
  by_cases h : 0 ≤ n
  · simp [h]
  · simp [h, ne_eq, List.prod_eq_zero_iff]
    exact ⟨fun h x hx he => h (he ▸ hx), fun h hx => h 0 hx rfl⟩

theorem distributePower (xs : List ℂ) (n : ℤ) (_defined : PowerDefined xs.prod n) :
    xs.prod ^ n = (xs.map (fun x => x ^ n)).prod := List.prod_zpow

theorem integerTower (x a : ℂ) (n : ℤ) (_hx : x ≠ 0) :
    (x ^ a) ^ n = x ^ (a * n) := (Complex.cpow_mul_int ..).symm

/-- With positive real inner exponent, a zero base is harmless precisely
    on the outer power's domain. Multiplication by a preserves Re's sign. -/
theorem towerDomain (x : ℂ) (a : ℝ) (b : ℂ) (ha : 0 < a) :
    PowerDefined (x ^ (a : ℂ)) b ↔ PowerDefined x ((a : ℂ) * b) := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  simp [PowerDefined, Complex.cpow_ne_zero_iff_of_exponent_ne_zero ha', ha.ne',
    mul_pos_iff_of_pos_left ha]

theorem positiveIntegerTower (x : ℂ) (a : ℝ) (n : ℤ) (_ha : 0 < a)
    (_defined : PowerDefined (x ^ (a : ℂ)) n) :
    (x ^ (a : ℂ)) ^ n = x ^ ((a : ℂ) * n) := (Complex.cpow_mul_int ..).symm

theorem nonnegativeTower (x a b : ℝ) (hx : 0 ≤ x) (_ha : 0 < a)
    (_defined : PowerDefined ((x : ℂ) ^ (a : ℂ)) b) :
    ((x : ℂ) ^ (a : ℂ)) ^ (b : ℂ) = (x : ℂ) ^ ((a : ℂ) * b) := by
  rw [Complex.cpow_mul_ofReal_nonneg hx, Complex.ofReal_cpow hx]

/-- The real branch with a negative inner exponent must keep the guard
    even if the combined exponent becomes positive. -/
theorem guardedRealTower (x a : ℝ) (b : ℂ) (hx : 0 ≤ x) (_ha : a < 0)
    (guard : (x : ℂ) ≠ 0) :
    ((x : ℂ) ^ (a : ℂ)) ^ b = (x : ℂ) ^ ((a : ℂ) * b) :=
  positiveTower x a b (lt_of_le_of_ne hx (Complex.ofReal_ne_zero.mp guard).symm)

example := guardedRealTower 2 (-1) (-1) (by norm_num) (by norm_num) (by norm_num)
example := positiveSum 1 [2] (by norm_num)
example := mergeDomain 0 [1, 2] (Or.inr (by norm_num))
example := negativeMergeDomain 2 [-1, 1] (-1) (by simp) (by simp)
example := mergeList 0 [1, 2] (Or.inr (by norm_num))
example := integerDomain 0 0
example := distributionDomain [0, 1] 2
example := distributePower [2, 3] (-1) (Or.inl (by norm_num))
example := integerTower 2 Complex.I (-2) (by norm_num)
example := towerDomain 0 2 1 (by norm_num)
example := positiveIntegerTower 0 2 3 (by norm_num) (positiveDomain _ _ (by norm_num))
example := nonnegativeTower 0 2 (1/2) (by simp) (by norm_num) (positiveDomain _ _ (by norm_num))

end Cedar.Rules
