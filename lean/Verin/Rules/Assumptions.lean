module

public import Verin.Rules.Facts
public import Mathlib.Analysis.Complex.Order

/-! Inference inventory for `assume`, `Known.closed` and the domain hook.
`ComplexOrder` compares real parts **with equal imaginary parts**. This is
Mathlib's `Complex.partialOrder`, not a lexicographic or total order. The
construction design also permits real-only comparisons: all positive uses
below still hold on that restriction. `z.im = 0` is the real membership bit.
An operand here is a value, i.e. evaluated on its domain. -/
public section
namespace Verin.Rules
open scoped ComplexOrder

/- Conjunction, scoped union of facts and discharge. `given` must stay;
   neither a dropped conjunct nor a fact depending on it can serve as proof. -/
theorem splitGuards (p q r : Prop) : ((p ∧ q) ∧ r) ↔ (p ∧ q ∧ r) := and_assoc
theorem dropTrue (p : Prop) : (p ∧ True) ↔ p := by simp
theorem rejectFalse (p : Prop) : ¬ (p ∧ False) := fun h => h.2
theorem joinFacts (scope p q : Prop) (hp : scope → p) (hq : scope → q) :
    scope → p ∧ q := fun h => ⟨hp h, hq h⟩
theorem dropProved (given old : Prop) (h : given → old) :
    (given ∧ old) ↔ given := and_iff_left_of_imp h

theorem dropComparison (given defined comparison : Prop) (domain : given → defined)
    (proof : given → defined → comparison) :
    (given ∧ defined ∧ comparison) ↔ given :=
  dropProved _ _ fun h => ⟨domain h, proof h (domain h)⟩

/-- The nontrivial case of `assume::defined`. Finite sums and products
    are total on evaluated arguments; powers need this additional check. -/
theorem definedPower (x a : ℂ) (h : x ≠ 0 ∨ 0 ≤ a) : PowerDefined x a := by
  rcases h with hx | ha
  · exact .inl hx
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp ha
  rcases hr.eq_or_lt with e | pos
  · exact .inr (.inl (Complex.ext e.symm hi.symm))
  · exact positiveDomain x a pos

theorem memberFact (s : Set ℂ) (p : ℂ → Prop) (hook : ∀ z ∈ s, p z) (x : ℂ)
    (member : x ∈ s) : p x := hook x member

theorem declaredMember (s : Set ℂ) (x : s) : (x : ℂ) ∈ s := x.property

theorem shareEquality (x y : ℂ) (h : x = y) (p : ℂ → Prop) : p x ↔ p y := by rw [h]

/-- Both directions are needed: exact readings can also discharge a guard.
    Swap operands for `>`/`≥` and for symmetric equalities. -/
theorem compareZero (x y : ℂ) (hy : y = 0) :
    (x ≠ y ↔ x ≠ 0) ∧ (x = y ↔ x = 0) ∧ (x < y ↔ x < 0) ∧
    (x ≤ y ↔ x ≤ 0) ∧ (y < x ↔ 0 < x) ∧ (y ≤ x ↔ 0 ≤ x) := by simp [hy]

example := splitGuards True True True
example := dropTrue True
example := rejectFalse True
example := joinFacts True True True id id
example := dropProved (0 < (1 : ℂ)) (1 ≠ (0 : ℂ)) (fun h => h.ne')
example := dropComparison True True True id (fun _ => id)
example := definedPower 0 0 (.inr le_rfl)
example := memberFact {z | (0 : ℂ) ≤ z} (0 ≤ ·) (fun _ h => h) 0 (show (0 : ℂ) ≤ 0 from le_rfl)
example := declaredMember Set.univ ⟨0, Set.mem_univ _⟩
example := shareEquality 1 1 rfl (0 < ·)
example := compareZero 1 0 rfl

/- Order. Strict comparisons also give the weak comparison by `strictOrder`. -/
theorem complexComparison (x y : ℂ) :
    (x < y ↔ x.re < y.re ∧ x.im = y.im) ∧ (x ≤ y ↔ x.re ≤ y.re ∧ x.im = y.im) :=
  ⟨Complex.lt_def, Complex.le_def⟩

/-- A test that compares two values is decided by what is known of their
    difference, for complex values too. -/
theorem testsFromDifference (x y : ℂ) :
    (x = y ↔ x - y = 0) ∧ (y < x ↔ 0 < x - y) ∧ (y ≤ x ↔ 0 ≤ x - y) := by
  have imaginary : y.im = x.im ↔ 0 = x.im - y.im :=
    ⟨fun h => (sub_eq_zero.mpr h.symm).symm, fun h => (sub_eq_zero.mp h.symm).symm⟩
  refine ⟨sub_eq_zero.symm, ?_, ?_⟩
  · rw [Complex.lt_def, Complex.lt_def, Complex.sub_re, Complex.sub_im, Complex.zero_re,
      Complex.zero_im]
    exact and_congr sub_pos.symm imaginary
  · rw [Complex.le_def, Complex.le_def, Complex.sub_re, Complex.sub_im, Complex.zero_re,
      Complex.zero_im]
    exact and_congr sub_nonneg.symm imaginary

theorem strictOrder (x y : ℂ) (h : x < y) : x ≤ y := h.le
theorem comparableReality (x y : ℂ) (h : x ≤ y) : x.im = 0 ↔ y.im = 0 := by
  rw [(Complex.le_def.mp h).2]
theorem belowNonpositive (x y : ℂ) (h : x ≤ y) (hy : y ≤ 0) : x ≤ 0 := h.trans hy
theorem belowNegative (x y : ℂ) (h : x ≤ y) (hy : y < 0) : x < 0 := h.trans_lt hy
theorem strictlyBelow (x y : ℂ) (h : x < y) (hy : y ≤ 0) : x < 0 := h.trans_le hy
theorem aboveNonnegative (x y : ℂ) (h : x ≤ y) (hx : 0 ≤ x) : 0 ≤ y := hx.trans h
theorem abovePositive (x y : ℂ) (h : x ≤ y) (hx : 0 < x) : 0 < y := hx.trans_le h
theorem strictlyAbove (x y : ℂ) (h : x < y) (hx : 0 ≤ x) : 0 < y := hx.trans_lt h

example := complexComparison Complex.I (1 + Complex.I)
example := strictOrder 0 1 (by norm_num [Complex.lt_def])
example := comparableReality 0 0 le_rfl
example := belowNonpositive 0 0 le_rfl le_rfl
example := belowNegative (-1) (-1) le_rfl (by norm_num [Complex.lt_def])
example := strictlyBelow (-1) 0 (by norm_num [Complex.lt_def]) le_rfl
example := aboveNonnegative 0 0 le_rfl le_rfl
example := abovePositive 1 1 le_rfl (by norm_num [Complex.lt_def])
example := strictlyAbove 0 1 (by norm_num [Complex.lt_def]) le_rfl

/- Sign closure and the three incompatible pairs. -/
theorem positiveClosure (x : ℂ) (h : 0 < x) : x ≠ 0 ∧ 0 ≤ x := ⟨h.ne', h.le⟩
theorem negativeClosure (x : ℂ) (h : x < 0) : x ≠ 0 ∧ x ≤ 0 := ⟨h.ne, h.le⟩
theorem zeroClosure (x : ℂ) (h : x = 0) : 0 ≤ x ∧ x ≤ 0 ∧ ∃ n : ℕ, x = n := by
  subst x; exact ⟨le_rfl, le_rfl, 0, zeroNatural⟩
theorem weakSignsZero (x : ℂ) (hp : 0 ≤ x) (hn : x ≤ 0) : x = 0 := le_antisymm hn hp
theorem nonzeroAbove (x : ℂ) (hn : x ≠ 0) (h : 0 ≤ x) : 0 < x := lt_of_le_of_ne h hn.symm
theorem nonzeroBelow (x : ℂ) (hn : x ≠ 0) (h : x ≤ 0) : x < 0 := lt_of_le_of_ne h hn
theorem signedReal (x : ℂ) (h : 0 ≤ x ∨ x ≤ 0) : x.im = 0 := by
  rcases h with h | h
  · exact (comparableReality _ _ h).mp rfl
  · exact (comparableReality _ _ h).mpr rfl

theorem incompatiblePositive (x : ℂ) : ¬ (0 < x ∧ x ≤ 0) := fun h => h.1.not_ge h.2
theorem incompatibleNegative (x : ℂ) : ¬ (x < 0 ∧ 0 ≤ x) := fun h => h.1.not_ge h.2
theorem incompatibleZero (x : ℂ) : ¬ (x = 0 ∧ x ≠ 0) := fun h => h.2 h.1

example := positiveClosure 1 (by norm_num [Complex.lt_def])
example := negativeClosure (-1) (by norm_num [Complex.lt_def])
example := zeroClosure 0 rfl
example := weakSignsZero 0 le_rfl le_rfl
example := nonzeroAbove 1 one_ne_zero (by norm_num [Complex.le_def])
example := nonzeroBelow (-1) (by simp) (by norm_num [Complex.le_def])
example := signedReal 0 (.inl le_rfl)
example := incompatiblePositive 1
example := incompatibleNegative (-1)
example := incompatibleZero 0

/- Standard domains. Cast witnesses encode the inclusions; scalar means
   commutativity, not permission to simplify an undefined product. -/
theorem scalarCommutes (x y : ℂ) : x * y = y * x := mul_comm ..
theorem naturalFacts (n : ℕ) : (∃ k : ℤ, (n : ℂ) = k) ∧ 0 ≤ (n : ℂ) := by
  exact ⟨⟨n, naturalInteger n⟩, by simp⟩
theorem integerFacts (k : ℤ) : ∃ q : ℚ, (k : ℂ) = q := ⟨k, (rationalInteger k).symm⟩
theorem rationalFacts (q : ℚ) : ∃ r : ℝ, (q : ℂ) = r := ⟨q, rationalReal q⟩
theorem realFacts (z : ℂ) : z.im = 0 ↔ ∃ r : ℝ, z = r := by
  constructor
  · exact fun h => ⟨z.re, Complex.ext rfl h⟩
  · rintro ⟨r, rfl⟩; rfl

theorem integerToNatural (k : ℤ) (h : 0 ≤ (k : ℂ)) : ∃ n : ℕ, (k : ℂ) = n := by
  have hr := (Complex.le_def.mp h).1
  simp only [Complex.zero_re, Complex.intCast_re] at hr
  exact ⟨k.toNat, nonnegativeInteger k (by exact_mod_cast hr)⟩

/-- The three distinct `InfiniteValue`s, not a coercion from `EReal` to
    complex infinity. No arithmetic is defined on these tags here. -/
inductive ScalarValue where
  | finite (z : ℂ)
  | positiveInfinity
  | negativeInfinity
  | complexInfinity

@[expose] def extendedReals : Set ScalarValue :=
  {v | (∃ r : ℝ, v = .finite r) ∨ v = .positiveInfinity ∨ v = .negativeInfinity}
@[expose] def extendedComplexes : Set ScalarValue :=
  {v | (∃ z : ℂ, v = .finite z) ∨ v = .complexInfinity}

theorem realExtended (r : ℝ) : ScalarValue.finite r ∈ extendedReals := .inl ⟨r, rfl⟩
theorem complexExtended (z : ℂ) : ScalarValue.finite z ∈ extendedComplexes := .inl ⟨z, rfl⟩

example := scalarCommutes Complex.I 2
example := naturalFacts 0
example := integerFacts (-3)
example := rationalFacts (1/3)
example := realFacts 1
example := integerToNatural 0 (by simp)
example := realExtended 2
example := complexExtended Complex.I

/- Half-lines and interval endpoint flags. The four branches are Mathlib's
   sets; no assumption that the endpoints are sorted or the set inhabited. -/
theorem halfLines (x : ℂ) :
    (x ∈ Set.Ioi 0 ↔ 0 < x) ∧ (x ∈ Set.Ici 0 ↔ 0 ≤ x) ∧
    (x ∈ Set.Iio 0 ↔ x < 0) ∧ (x ∈ Set.Iic 0 ↔ x ≤ 0) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

@[expose] def intervalSet (l u : ℂ) (left right : Bool) : Set ℂ :=
  if left then (if right then Set.Ioo l u else Set.Ioc l u)
  else (if right then Set.Ico l u else Set.Icc l u)

theorem intervalBounds (l u x : ℂ) (left right : Bool) (h : x ∈ intervalSet l u left right) :
    l ≤ x ∧ x ≤ u ∧ (left = true → l < x) ∧ (right = true → x < u) := by
  cases left <;> cases right <;> simp [intervalSet] at h ⊢
  · exact h
  · exact ⟨h.1, h.2.le, h.2⟩
  · exact ⟨h.1.le, h.2, h.1⟩
  · exact ⟨h.1.le, h.2.le, h⟩

theorem intervalReal (l u x : ℂ) (left right : Bool) (h : x ∈ intervalSet l u left right)
    (hl : l.im = 0) (_hu : u.im = 0) : x.im = 0 :=
  (comparableReality _ _ (intervalBounds _ _ _ _ _ h).1).mp hl

theorem intervalLower (l u x : ℂ) (left right : Bool) (h : x ∈ intervalSet l u left right)
    (hl : 0 ≤ l) : 0 ≤ x ∧ (left = true ∨ 0 < l → 0 < x) := by
  obtain ⟨lo, _, strict, _⟩ := intervalBounds _ _ _ _ _ h
  exact ⟨hl.trans lo, fun h => h.elim (fun o => hl.trans_lt (strict o)) (fun p => p.trans_le lo)⟩

theorem intervalUpper (l u x : ℂ) (left right : Bool) (h : x ∈ intervalSet l u left right)
    (hu : u ≤ 0) : x ≤ 0 ∧ (right = true ∨ u < 0 → x < 0) := by
  obtain ⟨_, hi, _, strict⟩ := intervalBounds _ _ _ _ _ h
  exact ⟨hi.trans hu, fun h => h.elim (fun o => (strict o).trans_le hu) (fun p => hi.trans_lt p)⟩

example := halfLines 0
example := intervalBounds 0 2 1 true true (by norm_num [intervalSet, Complex.lt_def])
example := intervalReal 0 0 0 false false (by simp [intervalSet]) rfl rfl
example := intervalLower 0 1 1 true false (by norm_num [intervalSet, Complex.lt_def]) le_rfl
example := intervalUpper (-1) 0 (-1) false true (by norm_num [intervalSet, Complex.lt_def]) le_rfl

end Verin.Rules
