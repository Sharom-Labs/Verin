module
public import Aeneas
import all Init.Internal.Order.Basic
import all Aeneas.Std.Primitives

/-! Aeneas's generic loop is monotone in its body. Exposing this fact to
Lean's partial-fixpoint elaborator permits extracted recursion under a loop. -/
namespace Cedar.Extracted.Checking

open Lean.Order
open Aeneas Std Result

@[partial_fixpoint_monotone]
public theorem loop_mono_applied {α : Type u} {β : Type v} {γ : Sort w} [PartialOrder γ]
    (f : γ → α → Result (ControlFlow α β)) (x : α) (mono : monotone f) :
    monotone (fun g => loop (f g) x) := by
  intro a b hab
  suffices le : ∀ y, loop (f a) y ⊑ loop (f b) y from le x
  apply loop.fixpoint_induct (f a) (fun k => ∀ y, k y ⊑ loop (f b) y)
  · refine admissible_pi_apply (fun (y : α) (r : Result β) => r ⊑ loop (f b) y) (fun y => ?_)
    intro c hc h
    exact csup_le hc h
  · intro k ih y
    conv => rhs; rw [loop]
    let T := Result (ControlFlow α β) × (α → Result β)
    have mon : monotone (fun (t : T) => Std.bind t.1 fun r =>
        match r with
        | .cont j => t.2 j
        | .done z => ok z) := by
      apply bind_mono
      · intro t s h; exact h.1
      · intro t s h r
        cases r with
        | cont j => exact h.2 j
        | done z => exact PartialOrder.rel_refl
    exact mon (f a y,k) (f b y,loop (f b)) ⟨mono a b hab y,ih⟩

end Cedar.Extracted.Checking
