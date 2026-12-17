module

public import Cedar.Rules.Arithmetic

/-! `none` denotes an undefined term, not a special complex value. These
    local steps compose along the expression DAG. They concern denotations,
    not how Rust discovers or shares the nodes. -/
public section
namespace Cedar.Rules

@[expose] def PowerDefined (x a : ℂ) : Prop := x ≠ 0 ∨ a = 0 ∨ 0 < a.re

@[expose] noncomputable def powerValue (x a : ℂ) : Option ℂ := by
  classical
  exact if PowerDefined x a then some (x ^ a) else none

theorem powerDomain (x a : ℂ) : (powerValue x a).isSome ↔ PowerDefined x a := by
  classical
  by_cases h : PowerDefined x a <;> simp [powerValue, h]

theorem powerAt (x a : ℂ) (h : PowerDefined x a) : powerValue x a = some (x ^ a) := by
  simp [powerValue, h]

theorem zeroExponentValue (x : ℂ) : powerValue x 0 = some 1 := by
  rw [powerAt _ _ (.inr (.inl rfl)), Complex.cpow_zero]

theorem nonnegativeDomain (x : ℂ) (a : ℝ) (ha : 0 ≤ a) : PowerDefined x a := by
  rcases ha.eq_or_lt with h | h
  · simp [PowerDefined, ← h]
  · exact .inr (.inr h)

theorem positiveDomain (x a : ℂ) (ha : 0 < a.re) : PowerDefined x a := Or.inr (Or.inr ha)

theorem nonpositiveDomain (x a : ℂ) (ha : a.re ≤ 0) (hne : a ≠ 0) :
    PowerDefined x a ↔ x ≠ 0 := by simp [PowerDefined, hne, not_lt.mpr ha]

theorem rejectZero (a : ℂ) (ha : a.re ≤ 0) (hne : a ≠ 0) : powerValue 0 a = none := by
  have h : ¬ PowerDefined 0 a := by rw [nonpositiveDomain _ _ ha hne]; simp
  simp [powerValue, h]

/-- Conjunction of child domains, with the operator's own side condition. -/
theorem binaryDomain (f : ℂ → ℂ → Option ℂ) (x y : Option ℂ) :
    (x.bind fun u => y.bind fun v => f u v).isSome ↔
      ∃ u v, x = some u ∧ y = some v ∧ (f u v).isSome := by
  cases x <;> cases y <;> simp

/-- A declared function is total, as `f : α → ℂ` in Lean (its arguments
    as one tuple), so a call is defined exactly where its arguments are. -/
theorem applicationDomain {α : Type} (f : α → ℂ) (x : Option α) :
    (x.map f).isSome ↔ x.isSome := by
  cases x <;> simp

theorem eraseProduct (t : Option ℂ) (h : t.isSome) : t.map (fun x => 0 * x) = some 0 := by
  cases t <;> simp_all

theorem eraseTerms (c d : ℚ) (t : Option ℂ) (h : t.isSome) (hc : c + d = 0) :
    t.map (fun x => (c : ℂ) * x + (d : ℂ) * x) = some 0 := by
  cases t <;> simp_all [collectTerms]

example := powerDomain 0 1
example := powerAt 0 0 (.inr (.inl rfl))
example := zeroExponentValue 0
example := nonnegativeDomain 0 0 le_rfl
example := positiveDomain 0 (1 + Complex.I) (by simp)
example := nonpositiveDomain 2 (-1) (by simp) (by simp)
example := rejectZero Complex.I (by simp) Complex.I_ne_zero
example := binaryDomain powerValue (some 2) (some 3)
example := applicationDomain (fun z : ℂ => z) (some 2)
example := eraseProduct (some 2) rfl
example := eraseTerms 2 (-2) (some 3) rfl (by norm_num)

end Cedar.Rules
