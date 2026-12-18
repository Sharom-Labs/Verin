module

public import Verin.Verified.Poly.Multivariate
import all Init.Internal.Order.Basic
import all Aeneas.Std.Primitives
import all Aeneas.Data.Coinductive.ITree

/-! Inversion rules for partial correctness. A returning loop has a finite
    derivation even if we have not proved a termination measure for all inputs.
    Failure and divergence have no such derivation. -/
public section
namespace Verin.Verified.Returned
open Aeneas Std Result ControlFlow WP

variable {α β : Type}

theorem splitBind {x : Result α} {k : α → Result β} {y : β}
    (h : Aeneas.Std.bind x k = ok y) : ∃ a, x = ok a ∧ k a = ok y := by
  cases x <;> simp_all

theorem post {x : Result α} {p : α → Prop} (s : x ⦃ p ⦄) {y : α} (h : x = ok y) : p y := by
  rw [h] at s
  simpa using s

section
unseal Result
open Lean.Order in
private theorem admissibleReturn (P : β → Prop) :
    admissible (fun x : Result β => ∀ b, x = ok b → P b) := by
  intro c hc h b eq
  have mem : c (ok b) := Aeneas.Data.Coinductive.ITree.csup_ret_mem
    (E := RustEffect) (c := c) hc eq
  exact h _ mem b rfl
end

theorem loopOk (body : α → Result (ControlFlow α β)) (P : α → β → Prop)
    (doneCase : ∀ a b, body a = ok (.done b) → P a b)
    (contCase : ∀ a a' b, body a = ok (.cont a') → P a' b → P a b) :
    ∀ a b, loop body a = ok b → P a b := by
  refine loop.fixpoint_induct body (fun f => ∀ a b, f a = ok b → P a b) ?_ ?_
  · exact Lean.Order.admissible_pi_apply _ (fun a => admissibleReturn (P a))
  · intro f ih a b h
    obtain ⟨r, hr, h⟩ := splitBind h
    cases r with
    | done x => exact Result.ok_injective h ▸ doneCase a x hr
    | cont x => exact contCase a x b hr (ih x b h)

end Verin.Verified.Returned
