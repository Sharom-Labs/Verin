module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Complex.Order
public import Verin.Rules.Facts
public import Verin.Rules.ListEvaluation

/-! What a sum or a product is known to be from what is known of its
    arguments, for any number of them. A value that is undefined has no
    property, so each theorem speaks of the values that are there. -/
public section
namespace Verin.Rules

/-- A property of 0 that adds up holds for a sum if it holds for every term:
    being a natural, whole, rational, or real number, `0 ≤ x`, or `x ≤ 0`. -/
theorem sumFactsList {α : Type*} [AddMonoid α] (p : α → Prop) (zero : p 0)
    (add : ∀ a b, p a → p b → p (a + b)) (xs : List (Option α))
    (h : ∀ x ∈ xs, ∀ a, x = some a → p a) : ∀ v, sumListValue xs = some v → p v := by
  induction xs with
  | nil =>
    intro v e
    have same : (0 : α) = v := by
      simpa [sumListValue, strictListValue, strictListSequence] using e
    exact same ▸ zero
  | cons x xs ih =>
    intro v e
    rw [sumListCons] at e
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp e
    exact add a b (h x List.mem_cons_self a ha)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)) b hb)

/-- The same for a product and a property of 1, such as `x ≠ 0`. -/
theorem productFactsList {α : Type*} [Monoid α] (p : α → Prop) (one : p 1)
    (mul : ∀ a b, p a → p b → p (a * b)) (xs : List (Option α))
    (h : ∀ x ∈ xs, ∀ a, x = some a → p a) : ∀ v, productListValue xs = some v → p v := by
  induction xs with
  | nil =>
    intro v e
    have same : (1 : α) = v := by
      simpa [productListValue, strictListValue, strictListSequence] using e
    exact same ▸ one
  | cons x xs ih =>
    intro v e
    rw [productListCons] at e
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp e
    exact mul a b (h x List.mem_cons_self a ha)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)) b hb)

/-- `z` is real and `z ≤ 0` (`true`) or `0 ≤ z` (`false`). -/
@[expose] def HasSign : Bool → ℂ → Prop
  | true, z => Nonpositive z
  | false, z => Nonnegative z

private theorem signZero (s : Bool) : HasSign s 0 := by
  cases s
  · exact ⟨0, Complex.ofReal_zero.symm, le_rfl⟩
  · exact ⟨0, Complex.ofReal_zero.symm, le_rfl⟩

private theorem signAdd (s : Bool) (a b : ℂ) (ha : HasSign s a) (hb : HasSign s b) :
    HasSign s (a + b) := by
  cases s
  · obtain ⟨x, rfl, hx⟩ := ha
    obtain ⟨y, rfl, hy⟩ := hb
    exact sumNonnegative x y hx hy
  · obtain ⟨x, rfl, hx⟩ := ha
    obtain ⟨y, rfl, hy⟩ := hb
    exact sumNonpositive x y hx hy

private theorem signAddNonzero (s : Bool) (a b : ℂ) (ha : HasSign s a) (hb : HasSign s b)
    (h : a ≠ 0 ∨ b ≠ 0) : a + b ≠ 0 := by
  cases s
  · obtain ⟨x, rfl, hx⟩ := ha
    obtain ⟨y, rfl, hy⟩ := hb
    exact sumNonzero x y (Or.inl ⟨hx, hy⟩) (h.imp Complex.ofReal_ne_zero.mp Complex.ofReal_ne_zero.mp)
  · obtain ⟨x, rfl, hx⟩ := ha
    obtain ⟨y, rfl, hy⟩ := hb
    exact sumNonzero x y (Or.inr ⟨hx, hy⟩) (h.imp Complex.ofReal_ne_zero.mp Complex.ofReal_ne_zero.mp)

private theorem signMultiply (s t : Bool) (a b : ℂ) (ha : HasSign s a) (hb : HasSign t b) :
    HasSign (Bool.xor s t) (a * b) := by
  cases s <;> cases t <;> obtain ⟨x, rfl, hx⟩ := ha <;> obtain ⟨y, rfl, hy⟩ := hb
  · exact productSameSign x y (Or.inl ⟨hx, hy⟩)
  · exact productOppositeSign x y (Or.inl ⟨hx, hy⟩)
  · exact productOppositeSign x y (Or.inr ⟨hx, hy⟩)
  · exact productSameSign x y (Or.inr ⟨hx, hy⟩)

/-- Terms of one sign add up to that sign. -/
theorem sumSignList (s : Bool) (xs : List (Option ℂ))
    (h : ∀ x ∈ xs, ∀ a, x = some a → HasSign s a) :
    ∀ v, sumListValue xs = some v → HasSign s v :=
  sumFactsList (HasSign s) (signZero s) (signAdd s) xs h

/-- If one of the terms isn't 0 either, the sum isn't 0. -/
theorem sumNonzeroList (s : Bool) (xs : List (Option ℂ))
    (h : ∀ x ∈ xs, ∀ a, x = some a → HasSign s a)
    (one : ∃ x ∈ xs, ∀ a, x = some a → a ≠ 0) :
    ∀ v, sumListValue xs = some v → v ≠ 0 := by
  induction xs with
  | nil =>
    obtain ⟨x, hx, _⟩ := one
    exact absurd hx List.not_mem_nil
  | cons x xs ih =>
    intro v e
    rw [sumListCons] at e
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp e
    have rest : ∀ y ∈ xs, ∀ a, y = some a → HasSign s a :=
      fun y hy => h y (List.mem_cons_of_mem x hy)
    refine signAddNonzero s a b (h x List.mem_cons_self a ha) (sumSignList s xs rest b hb) ?_
    obtain ⟨y, hy, nonzero⟩ := one
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Or.inl (nonzero a ha)
    · exact Or.inr (ih rest ⟨y, hy, nonzero⟩ b hb)

/-- The sign of a product changes with each factor that is `≤ 0`. -/
theorem productSignList (xs : List (Bool × Option ℂ))
    (h : ∀ x ∈ xs, ∀ a, x.2 = some a → HasSign x.1 a) :
    ∀ v, productListValue (xs.map Prod.snd) = some v →
      HasSign (xs.foldr (fun x s => Bool.xor x.1 s) false) v := by
  induction xs with
  | nil =>
    intro v e
    have same : (1 : ℂ) = v := by
      simpa [productListValue, strictListValue, strictListSequence] using e
    subst same
    exact (⟨1, Complex.ofReal_one.symm, zero_le_one⟩ : Nonnegative 1)
  | cons x xs ih =>
    intro v e
    rw [List.map_cons, productListCons] at e
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp e
    rw [List.foldr_cons]
    exact signMultiply _ _ a b (h x List.mem_cons_self a ha)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)) b hb)

/-- The value of a product with a factor 0, wherever it has one. -/
theorem productZeroList (xs : List (Option ℂ)) (h : ∃ x ∈ xs, ∀ a, x = some a → a = 0) :
    ∀ v, productListValue xs = some v → v = 0 := by
  induction xs with
  | nil =>
    obtain ⟨x, hx, _⟩ := h
    exact absurd hx List.not_mem_nil
  | cons x xs ih =>
    intro v e
    rw [productListCons] at e
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨y, hy, zero⟩ := h
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [zero a ha, zero_mul]
    · rw [ih ⟨y, hy, zero⟩ b hb, mul_zero]

/-- A positive power of 0. -/
theorem zeroPositivePower (x a : ℂ) (hx : x = 0) (ha : 0 < a.re) : x ^ a = 0 := by
  have nonzero : a ≠ 0 := by
    rintro rfl
    simp at ha
  rw [hx, Complex.zero_cpow nonzero]

/-- The sign of an exact number. -/
theorem rationalSigns (q : ℚ) : (0 ≤ q → HasSign false q) ∧ (q ≤ 0 → HasSign true q) ∧
    (q ≠ 0 → (q : ℂ) ≠ 0) :=
  ⟨fun h => ⟨q, rationalReal q, Rat.cast_nonneg.mpr h⟩,
    fun h => ⟨q, rationalReal q, Rat.cast_nonpos.mpr h⟩, Rat.cast_ne_zero.mpr⟩

open scoped ComplexOrder in
/-- A number that compares with a real number is real. -/
theorem comparedWithReal (a z : ℂ) (ha : a.im = 0) (h : a ≤ z ∨ z ≤ a) : z.im = 0 :=
  h.elim (fun h => (Complex.le_def.mp h).2.symm.trans ha)
    (fun h => (Complex.le_def.mp h).2.trans ha)

open Polynomial in
/-- A root of an irreducible polynomial of another degree than 1 isn't 0. -/
theorem irreducibleRootNonzero (p : ℚ[X]) (irreducible : Irreducible p)
    (notLinear : p.natDegree ≠ 1) (z : ℂ) (root : aeval z p = 0) : z ≠ 0 := by
  rintro rfl
  have constant : p.coeff 0 = 0 := by
    have e := (coeff_zero_eq_aeval_zero' (A := ℂ) p).trans root
    exact (algebraMap ℚ ℂ).injective (e.trans (map_zero _).symm)
  have rational : IsRoot p 0 := (coeff_zero_eq_eval_zero p).symm.trans constant
  exact notLinear
    (natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root irreducible rational))

/-- The sign of a root that isn't 0, from an interval on one side of 0. -/
theorem isolatedRootSign (a b r : ℝ) (low : a ≤ r) (high : r ≤ b) (nonzero : (r : ℂ) ≠ 0) :
    (0 ≤ a → 0 < r) ∧ (b ≤ 0 → r < 0) :=
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mp nonzero
  ⟨fun h => lt_of_le_of_ne (h.trans low) hr.symm, fun h => lt_of_le_of_ne (high.trans h) hr⟩

end Verin.Rules
