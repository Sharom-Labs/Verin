import Cedar.Verified.Translation.Semantics

/-! Proof-lane obligations, deliberately not imported by Cedar.Audit.
    These are propositions, not trusted declarations or unfinished proofs. -/

namespace Cedar.Translation.ProofGoals

open Aeneas.Std cedar_lean.translation.core Cedar.Verified.Translation

/-- Full theorem. Prove first for primitive operations, then compose through
    source expressions and explicit guards. Algebra is proved separately. -/
def fullPreservation : Prop :=
  ∀ env expr guards output, validExpr env expr → validGuards env guards →
    translate expr guards = .ok (some output) → PreservesMeaning env expr guards output

/-- Refine the real selection test: variables have their declared type;
    casts commute with the real elementary functions. For log use the
    intrinsic nonnegative fact and the nonzero domain condition. -/
def valueSelection : Prop :=
  ∀ env expr ast, validExpr env expr → sourceDefined env expr →
    value expr .Complex = .ok ast → astValue env ast = some (.complex (sourceValue env expr))

/-- Prove no primitive obligation is skipped, even when an inner operation
    is partial. Use PowerDefined for symbolic exponents and its equivalent
    numeric rules for literal exponents. In the tangent case, normalize the
    possible real cosine cast before comparing with the source pole. -/
def primitiveDomains : Prop :=
  ∀ env expr clauses, validExpr env expr → domains expr = .ok clauses →
    ∃ props, astProps env clauses = some props ∧ (AllTrue props ↔ sourceDefined env expr)

/-- Reject partial propositions; preserve relational/membership truth and
    propositional connectives for accepted guards, including real order. -/
def guardMeaning : Prop :=
  ∀ env source target, validGuard env source → condition source = .ok (some target) →
    astProp env target = sourceProp env source

/-- The extracted function does not diverge or error on finite accepted input.
    `none` is the deliberate refusal of an unsupported partial proposition. -/
def terminates : Prop :=
  ∀ expr guards, ∃ result, translate expr guards = .ok result

end Cedar.Translation.ProofGoals
