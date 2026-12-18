module

public import Verin.Verified.Translation.Guards

/-! End-to-end correctness of the extracted translation core under the
    adapter contract. No validity assumption is needed for termination. -/
public section
namespace Verin.Verified.Translation
open Aeneas.Std verin_lean.translation.core

/-- Every finite input returns. Refusing a partial guard returns `none`. -/
theorem terminates : ∀ expr guards, ∃ result, translate expr guards = .ok result := by
  intro expr guards
  -- The termination components of the invariants are independent of the environment.
  let env : Env := ⟨fun _ => 0, fun _ => .real 0⟩
  obtain ⟨out, hg, _⟩ := guardsResult env guards
  cases out with
  | none => exact ⟨none, by simp [translate, hg]⟩
  | some ts =>
    obtain ⟨_, c, _, _, hc, _⟩ := selectValue env expr
    obtain ⟨ds, hd, _⟩ := domainResult env expr
    obtain ⟨cs, hj, _⟩ := joinClauses env ts ds
    exact ⟨some ⟨c, cs⟩, by simp [translate, hg, hc, hd, hj]⟩

/-- The guard list precedes the primitive clauses in the output. Its
    interpretation cannot fail, even at a point outside the source domain. -/
theorem fullPreservation :
    ∀ env expr guards output, validExpr env expr → validGuards env guards →
      translate expr guards = .ok (some output) → PreservesMeaning env expr guards output := by
  intro env expr guards output hv hg h
  obtain ⟨out, ho, eo⟩ := guardsResult env guards
  cases out with
  | none => simp [translate, ho] at h
  | some ts =>
    obtain ⟨gs, hs, ht⟩ := eo ts rfl hg
    obtain ⟨_, c, _, _, hc, _⟩ := selectValue env expr
    obtain ⟨ds, hd, _⟩ := domainResult env expr
    obtain ⟨ps, hp, ep⟩ := primitiveDomains env expr ds hv hd
    obtain ⟨cs, hj, ej⟩ := joinClauses env ts ds
    have he := ej gs ps ht hp
    simp [translate, ho, hc, hd, hj] at h
    subst output
    refine ⟨⟨_, he⟩, ?_, fun inside => valueSelection env expr c hv inside.1 hc⟩
    simp [targetDomain, sourceDomain, he, hs, allAppend, ep, and_comm]

/-- Equality as partial values, with no choice of a value outside the domain. -/
theorem translationDenotation {env expr guards output} (hv : validExpr env expr)
    (hg : validGuards env guards) (h : translate expr guards = .ok (some output)) :
    targetDenotation env output = sourceDenotation env expr guards :=
  sameDenotation (fullPreservation env expr guards output hv hg h)

end Verin.Verified.Translation
