module

public import Verin.Rules.ComplexParts
public import Verin.Rules.ListFacts
public import Verin.Rules.ListFlatten
public import Verin.Rules.ListIdentities
public import Verin.Rules.ListPermutation

/-! Absolute value, sign, phase, and the real and imaginary parts of sums and
    products with any number of operands: a sign that comes out of a sum,
    and factors that come out of a product wherever they stand in it. -/
public section
namespace Verin.Rules

/-- `sign` of a product. -/
theorem signMultiplyList (xs : List (Option ℂ)) :
    (productListValue xs).map signValue = productListValue (xs.map (Option.map signValue)) := by
  induction xs with
  | nil =>
    have one : signValue 1 = 1 := by simpa using signPositive 1 one_pos
    rw [List.map_nil, emptyProductValue]
    exact congrArg some one
  | cons x xs ih =>
    rw [List.map_cons, productListCons, productListCons, ← ih]
    cases x with
    | none => rfl
    | some a =>
      cases productListValue xs with
      | none => rfl
      | some b => exact congrArg some (signMultiply a b)

/-- Multiplying every term by -1 negates the sum. -/
theorem negateTermsList (xs : List (Option ℂ)) :
    sumListValue (xs.map (Option.map (-1 * ·))) = (sumListValue xs).map (-·) := by
  induction xs with
  | nil =>
    rw [List.map_nil, emptySumValue]
    exact congrArg some neg_zero.symm
  | cons x xs ih =>
    rw [List.map_cons, sumListCons, sumListCons, ih]
    cases x with
    | none => rfl
    | some a =>
      cases sumListValue xs with
      | none => rfl
      | some b =>
        have e : -1 * a + -b = -(a + b) := by rw [neg_one_mul, neg_add]
        exact congrArg some e

theorem absNegatedSum (xs : List (Option ℂ)) :
    (sumListValue xs).map absValue =
      (sumListValue (xs.map (Option.map (-1 * ·)))).map absValue := by
  rw [negateTermsList]
  cases sumListValue xs with
  | none => rfl
  | some a => exact congrArg some (absNegate a).symm

theorem signNegatedSum (xs : List (Option ℂ)) :
    (sumListValue xs).map signValue =
      (sumListValue (xs.map (Option.map (-1 * ·)))).map (-1 * signValue ·) := by
  rw [negateTermsList]
  cases sumListValue xs with
  | none => rfl
  | some a =>
    have e : signValue a = -1 * signValue (-a) := by rw [signNegate, neg_one_mul, neg_neg]
    exact congrArg some e

private theorem realProduct (cs : List (Option ℂ))
    (real : ∀ c ∈ cs, ∀ a, c = some a → a.im = 0) :
    ∀ v, productListValue cs = some v → v.im = 0 :=
  productFactsList (fun a : ℂ => a.im = 0) Complex.one_im
    (fun a b (ha : a.im = 0) (hb : b.im = 0) => by
      show (a * b).im = 0
      rw [Complex.mul_im, ha, hb, mul_zero, zero_mul, add_zero]) cs real

/-- A component `part` that real factors come out of: both of them do. -/
private theorem partRealFactors (part : ℂ → ℂ)
    (factor : ∀ (c : ℝ) (z : ℂ), part ((c : ℂ) * z) = (c : ℂ) * part z)
    (xs cs rest : List (Option ℂ)) (order : xs.Perm (cs ++ rest))
    (real : ∀ c ∈ cs, ∀ a, c = some a → a.im = 0) :
    (productListValue xs).map part =
      productListValue (cs ++ [(productListValue rest).map part]) := by
  rw [multiplyPermuteList order, productListAppend, productListAppend, singletonProductValue]
  cases h : productListValue cs with
  | none => rfl
  | some c =>
    cases productListValue rest with
    | none => rfl
    | some z =>
      have e : c = ((c.re : ℝ) : ℂ) := Complex.ext rfl (realProduct cs real c h)
      have moved : part (c * z) = c * part z := by
        rw [e]
        exact factor c.re z
      exact congrArg some moved

theorem realPartRealFactors (xs cs rest : List (Option ℂ)) (order : xs.Perm (cs ++ rest))
    (real : ∀ c ∈ cs, ∀ a, c = some a → a.im = 0) :
    (productListValue xs).map realPartValue =
      productListValue (cs ++ [(productListValue rest).map realPartValue]) :=
  partRealFactors realPartValue realPartRealFactor xs cs rest order real

theorem imaginaryPartRealFactors (xs cs rest : List (Option ℂ)) (order : xs.Perm (cs ++ rest))
    (real : ∀ c ∈ cs, ∀ a, c = some a → a.im = 0) :
    (productListValue xs).map imaginaryPartValue =
      productListValue (cs ++ [(productListValue rest).map imaginaryPartValue]) :=
  partRealFactors imaginaryPartValue imaginaryPartRealFactor xs cs rest order real

/-- Positive factors don't change the phase. They still have to be defined,
    which the left side of `bind` says. -/
theorem phasePositiveFactors (xs cs rest : List (Option ℂ)) (order : xs.Perm (cs ++ rest))
    (positive : ∀ c ∈ cs, ∀ a, c = some a → ∃ r : ℝ, a = r ∧ 0 < r) :
    (productListValue xs).bind phaseValue =
      (productListValue cs).bind fun _ => (productListValue rest).bind phaseValue := by
  rw [multiplyPermuteList order, productListAppend]
  cases h : productListValue cs with
  | none => rfl
  | some c =>
    cases productListValue rest with
    | none => rfl
    | some z =>
      obtain ⟨r, e, hr⟩ := productFactsList (fun a : ℂ => ∃ r : ℝ, a = r ∧ 0 < r)
        ⟨1, Complex.ofReal_one.symm, one_pos⟩
        (fun a b ha hb => by
          obtain ⟨x, rfl, hx⟩ := ha
          obtain ⟨y, rfl, hy⟩ := hb
          exact ⟨x * y, (Complex.ofReal_mul x y).symm, mul_pos hx hy⟩) cs positive c h
      have same : phaseValue (c * z) = phaseValue z := by
        rw [e]
        exact phasePositiveFactor r hr z
      exact same

end Verin.Rules
