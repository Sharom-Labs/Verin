module

public import Cedar.Rules.Membership

/-! Ordered inputs have real witnesses. Sign conclusions give both a real
    witness for the complex result and its order bound. -/
public section
namespace Cedar.Rules

@[expose] def Nonnegative (z : ℂ) : Prop := ∃ r : ℝ, z = r ∧ 0 ≤ r
@[expose] def Nonpositive (z : ℂ) : Prop := ∃ r : ℝ, z = r ∧ r ≤ 0

theorem strictPositive (z : ℂ) (h : Nonnegative z) (hn : z ≠ 0) :
    ∃ r : ℝ, z = r ∧ 0 < r := by
  obtain ⟨r, rfl, hr⟩ := h
  exact ⟨r, rfl, lt_of_le_of_ne hr (Complex.ofReal_ne_zero.mp hn).symm⟩

theorem strictNegative (z : ℂ) (h : Nonpositive z) (hn : z ≠ 0) :
    ∃ r : ℝ, z = r ∧ r < 0 := by
  obtain ⟨r, rfl, hr⟩ := h
  exact ⟨r, rfl, lt_of_le_of_ne hr (Complex.ofReal_ne_zero.mp hn)⟩

theorem bothSigns (z : ℂ) (hp : Nonnegative z) (hn : Nonpositive z) : z = 0 := by
  obtain ⟨r, rfl, hr⟩ := hp
  obtain ⟨s, h, hs⟩ := hn
  rw [← Complex.ofReal_injective h] at hs
  exact Complex.ofReal_eq_zero.mpr (le_antisymm hs hr)

theorem sumNonnegative (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Nonnegative (x + (y : ℂ)) :=
  ⟨x+y, realAdd x y, add_nonneg hx hy⟩
theorem sumNonpositive (x y : ℝ) (hx : x ≤ 0) (hy : y ≤ 0) : Nonpositive (x + (y : ℂ)) :=
  ⟨x+y, realAdd x y, add_nonpos hx hy⟩

theorem sumNonzero (x y : ℝ) (h : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0))
    (hn : x ≠ 0 ∨ y ≠ 0) : (x : ℂ) + y ≠ 0 := by
  rw [realAdd, Complex.ofReal_ne_zero]
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact fun hz => hn.elim (fun h => h ((add_eq_zero_iff_of_nonneg hx hy).mp hz).1)
      (fun h => h ((add_eq_zero_iff_of_nonneg hx hy).mp hz).2)
  · intro hz
    have e := (add_eq_zero_iff_of_nonneg (neg_nonneg.mpr hx) (neg_nonneg.mpr hy)).mp
      (by rw [← neg_add, hz, neg_zero])
    simp only [neg_eq_zero] at e
    exact hn.elim (fun h => h e.1) (fun h => h e.2)

theorem productNonzero (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := mul_ne_zero hx hy

theorem productSameSign (x y : ℝ) (h : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)) :
    Nonnegative ((x : ℂ) * y) := by
  refine ⟨x*y, realMultiply x y, ?_⟩
  exact h.elim (fun p => mul_nonneg p.1 p.2) (fun p => mul_nonneg_of_nonpos_of_nonpos p.1 p.2)

theorem productOppositeSign (x y : ℝ) (h : (0 ≤ x ∧ y ≤ 0) ∨ (x ≤ 0 ∧ 0 ≤ y)) :
    Nonpositive ((x : ℂ) * y) := by
  refine ⟨x*y, realMultiply x y, ?_⟩
  exact h.elim (fun p => mul_nonpos_of_nonneg_of_nonpos p.1 p.2)
    (fun p => mul_nonpos_of_nonpos_of_nonneg p.1 p.2)

theorem powerNonzero (x a : ℂ) (hx : x ≠ 0) : x ^ a ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl hx)

theorem negativePowerNonzero (x a : ℂ) (ha : a.re < 0) (h : PowerDefined x a) : x ^ a ≠ 0 :=
  powerNonzero x a ((retainedPole x a ha).mp h)

theorem nonnegativePower (x a : ℝ) (hx : 0 ≤ x) (_defined : PowerDefined x a) :
    Nonnegative ((x : ℂ) ^ (a : ℂ)) :=
  ⟨x^a, (Complex.ofReal_cpow hx a).symm, Real.rpow_nonneg hx a⟩

theorem evenPower (x : ℝ) (n : ℤ) (hn : Even n) (h : PowerDefined x n) :
    Nonnegative ((x : ℂ) ^ n) := ⟨x^n, realIntegerPower x n h, hn.zpow_nonneg x⟩

theorem oddPower (x : ℝ) (n : ℤ) (hx : x ≤ 0) (hn : Odd n) (h : PowerDefined x n) :
    Nonpositive ((x : ℂ) ^ n) := ⟨x^n, realIntegerPower x n h, hn.zpow_nonpos hx⟩

example := strictPositive 1 ⟨1, by simp, by simp⟩ one_ne_zero
example := strictNegative (-1) ⟨-1, by simp, by simp⟩ (by simp)
example := bothSigns 0 ⟨0, by simp, le_rfl⟩ ⟨0, by simp, le_rfl⟩
example := sumNonnegative 1 2 (by norm_num) (by norm_num)
example := sumNonpositive 0 (-2) le_rfl (by norm_num)
example := sumNonzero 0 (-2) (by norm_num) (by norm_num)
example := productNonzero 1 Complex.I one_ne_zero Complex.I_ne_zero
example := productSameSign (-2) (-3) (by norm_num)
example := productOppositeSign (-2) 3 (by norm_num)
example := powerNonzero Complex.I 2 Complex.I_ne_zero
example := negativePowerNonzero 1 (-1) (by simp) (Or.inl one_ne_zero)
example := nonnegativePower 0 0 le_rfl (by simp [PowerDefined])
example := evenPower (-1) (-2) (by decide) (Or.inl (by norm_num))
example := oddPower (-1) (-3) (by norm_num) (by decide) (Or.inl (by norm_num))

/-- The representation-only row: bits 7, 8, 9 are pattern, pending, hold.
    Start with zero for the full node or resume a partial fold. -/
theorem markerUnion (bits : List UInt32) (initial : UInt32) (i : ℕ)
    (hi : i = 7 ∨ i = 8 ∨ i = 9) :
    (bits.foldl (fun acc child => acc ||| (child &&& 0x380)) initial).toBitVec.getLsbD i = true ↔
      initial.toBitVec.getLsbD i = true ∨ ∃ child ∈ bits, child.toBitVec.getLsbD i = true := by
  have mask : (896#32).getLsbD i = true := by
    rcases hi with rfl | rfl | rfl <;> decide
  induction bits generalizing initial with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    simp [UInt32.toBitVec_or, UInt32.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and,
      mask, or_assoc]

example := markerUnion [0x80, 0x204] 0 9 (by simp)

end Cedar.Rules
