module
public import Mathlib.Basic.Complex.Basic
public import Verin.Rules.SpecialValueOptions

/-! Quantities as Verin checks them: a number in coherent SI units and a
    signature, which holds the dimension, the powers of angles, and the kind
    of quantity. Which signatures fit is left open. -/
@[expose] public section
namespace Verin.Rules

structure Quantity (σ : Type*) where
  coefficient : ℂ
  signature : σ

open Classical in
/-- `as_kind`: the same number with the signature of the kind, undefined
    where the quantity does not fit that kind. -/
noncomputable def asKind {σ : Type*} (fits : σ → σ → Prop) (kind : σ) (q : Quantity σ) :
    Option (Quantity σ) :=
  if fits q.signature kind then some ⟨q.coefficient, kind⟩ else none

/-- Naming the kind a quantity already has changes nothing. Every quantity
    fits its own kind, so nothing is undefined either. -/
theorem redundantQuantityKind {σ : Type*} (fits : σ → σ → Prop) (own : ∀ s, fits s s)
    (kind : σ) (q : Option (Quantity σ)) (h : ∀ p, q = some p → p.signature = kind) :
    q.bind (asKind fits kind) = q := by
  cases q with
  | none => rfl
  | some p =>
    obtain ⟨c, s⟩ := p
    obtain rfl : s = kind := h _ rfl
    simp [asKind, own]

/-- A difference of temperatures, in kelvin. -/
@[ext] structure TemperatureDifference where
  kelvin : ℂ

/-- An absolute temperature, in kelvin. There is no sum of two of them, only
    a difference, and a temperature that differs from one by a difference. -/
@[ext] structure AbsoluteTemperature where
  kelvin : ℂ

/-- What a sum of two terms with one negated absolute temperature means:
    `a K + (-b) K` is the difference from `b K` to `a K`. -/
def temperatureDifference (a b : AbsoluteTemperature) : TemperatureDifference :=
  ⟨a.kelvin - b.kelvin⟩

/-- A difference added to a temperature. -/
def warmed (d : TemperatureDifference) (b : AbsoluteTemperature) : AbsoluteTemperature :=
  ⟨d.kelvin + b.kelvin⟩

/-- The rule adds the readings `a` and `-b` and marks the sum as a
    difference. It is the only difference that leads from `b` back to `a`. -/
theorem temperatureDifferences (readings : Option (ℂ × ℂ)) :
    readings.map (fun (a, c) => temperatureDifference ⟨a⟩ ⟨-c⟩) =
        readings.map (fun (a, c) => (⟨a + c⟩ : TemperatureDifference)) ∧
      ∀ (a b : AbsoluteTemperature) (d : TemperatureDifference),
        warmed d b = a ↔ d = temperatureDifference a b := by
  constructor
  · cases readings with
    | none => rfl
    | some p =>
      obtain ⟨a, c⟩ := p
      exact congrArg some (TemperatureDifference.ext (sub_neg_eq_add a c))
  · intro a b d
    rw [AbsoluteTemperature.ext_iff, TemperatureDifference.ext_iff]
    exact eq_sub_iff_add_eq.symm

end Verin.Rules
