module
public import Verin.Rules.ListEvaluation

@[expose] public section
namespace Verin.Rules

/-- Sequence all operands, including operands erased by a specialization. -/
def specialPair (x : Option α) (y : Option β) : Option (α × β) :=
  x.bind fun a => y.map fun b => (a, b)

def specialTriple (x : Option α) (y : Option β) (z : Option γ) : Option (α × β × γ) :=
  specialPair x (specialPair y z)

theorem specialValueCongr {xs : Option α} {f g : α → Option β}
    (h : ∀ a, xs = some a → f a = g a) : xs.bind f = xs.bind g := by
  cases xs with
  | none => rfl
  | some a => exact h a rfl

end Verin.Rules
