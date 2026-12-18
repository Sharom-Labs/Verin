module
public import Verin.Verified.Checking.Semantics

/-! Agreement on the common arithmetic syntax with the expression translator.
    Its sign hints are irrelevant and a root proposal has no denotation. -/
@[expose] public noncomputable section
open verin_checking.core.closed verin_lean.translation.core
namespace Verin.Verified.Checking
open Translation (sourceValue sourceDefined)
local instance (p : Prop) : Decidable p := Classical.propDecidable p

inductive Reads : ClosedKind → Expr → Prop where
  | literal : Reads (.Literal i) ⟨.Literal i neg, hint⟩
  | add : Reads a x → Reads b y → Reads (.Binary .Add a b)
      ⟨.Arithmetic .Sum (.Pair (.One x) (.One y)),hint⟩
  | multiply : Reads a x → Reads b y → Reads (.Binary .Multiply a b)
      ⟨.Arithmetic .Product (.Pair (.One x) (.One y)),hint⟩
  | power : Reads a x → Reads b y → Reads (.Binary (.Power root) a b) ⟨.Power x y,hint⟩

private theorem same (env : Environment) {e x} (h : Reads e x) :
    source env e = if sourceDefined env.toEnv x then .number (sourceValue env.toEnv x) else .undefined := by
  induction h with
  | literal => simp [source,sourceDefined,sourceValue]
  | add _ _ ih ik | multiply _ _ ih ik | power _ _ ih ik =>
    simp only [source,ih,ik,sourceDefined,sourceValue,Translation.argsDefined,Translation.sourceValues]
    split_ifs <;> simp_all [combine,absent,interpret,Translation.combine]

theorem translationAgreement (env : Environment) {e x} (h : Reads e x) :
    sourceDenotation env e = Translation.sourceDenotation env.toEnv x .Empty := by
  rw [sourceDenotation,same env h]
  simp [Translation.sourceDenotation,Translation.sourceDomain,Translation.sourceProps,Translation.AllTrue]
  split <;> rfl

def translated : Comparison → Relation
  | .Equal => .Equal
  | .NotEqual => .NotEqual
  | .Less => .Less
  | .LessEqual => .LessEqual

/-- The translator reports `none` on a missing comparison operand. A guard
    interprets that as false, a piecewise test as undefined. -/
theorem comparisonAgreement (env : Environment) {a b x y} (ha : Reads a x) (hb : Reads b y)
    (r : Comparison) (strict : Bool) :
    source env (.Binary (.Compare r strict) a b) =
      match Translation.sourceProp env.toEnv (.Compare (translated r) x y) with
      | some p => .test p
      | none => if strict then .undefined else .test False := by
  simp only [source,same env ha,same env hb,Translation.sourceProp]
  split_ifs <;> cases strict <;> cases r <;> simp_all [combine,interpret,absent,translated,relation]
