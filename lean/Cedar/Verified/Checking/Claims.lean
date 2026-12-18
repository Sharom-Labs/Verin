module
public import Cedar.Verified.Checking.Evaluation

/-! Positive decisions of the actual extracted property dispatcher. No
    vacuous success on an unevaluated or undefined left hand side. -/
@[expose] public section
open Aeneas Std Result cedar_arithmetic rational
open cedar_checking.core.gaussian cedar_checking.core.closed
namespace Cedar.Verified.Checking
open Poly (Exec)
open Returned

def WellFormed : Property → Prop
  | .Equation c a b | .Step c a b | .Assume c a b => Valid c ∧ Valid a ∧ Valid b
  | .Value x e => Canonical x ∧ Valid e

def EqualAt (env : Environment) (c a b : ClosedKind) :=
  source env c = .test True ∧ ∃ v, sourceDenotation env a = some v ∧ sourceDenotation env b = some v

def Holds (env : Environment) : Property → Prop
  | .Equation c a b | .Step c a b => EqualAt env c a b
  | .Assume c a b => EqualAt env c a b ∨ (source env c = .test False ∧ sourceDenotation env b = none)
  | .Value x e => sourceDenotation env e = some (denote x)

variable {env : Environment} {lits : Aeneas.Std.Slice Rational}

private theorem agreesOk {x : Gaussian} (hx : Canonical x) {y : Exact} {m : Meaning}
    (hy : Sound m y) (h : agrees x y = ok true) : numeric m = some (denote x) := by
  cases y <;> simp [agrees] at h
  obtain ⟨ny,rfl⟩ := hy
  rw [(post (equalOk hx ny) h).mp rfl]; rfl

private theorem equationOk (table : Table env lits) (run : Exec) (c a b : ClosedKind)
    (valid : Valid c ∧ Valid a ∧ Valid b) (assume : Bool)
    (h : equation c a b assume lits run = ok (.Ok true)) :
    EqualAt env c a b ∨ (assume = true ∧ source env c = .test False ∧ sourceDenotation env b = none) := by
  simp only [equation,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨t,ht,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  have st := eval_sound table run c valid.1 ht
  cases t <;> simp at h
  rename_i p
  cases p <;> simp at h
  · cases assume <;> simp at h
    obtain ⟨y,hy,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    have sy := eval_sound table run b valid.2.2 hy
    cases y <;> simp at h
    exact Or.inr ⟨rfl,by simpa [Sound] using st,by rw [sourceDenotation,show source env b = .undefined from sy]; rfl⟩
  · obtain ⟨x,hx,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    have sx := eval_sound table run a valid.2.1 hx
    cases x <;> simp at h
    obtain ⟨nx,ex⟩ := sx
    obtain ⟨y,hy,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    simp at h
    obtain ⟨r,hr,h⟩ := splitBind h
    simp at h; subst r
    exact Or.inl ⟨by simpa [Sound] using st,_,by rw [sourceDenotation,ex]; rfl,
      agreesOk nx (eval_sound table run b valid.2.2 hy) hr⟩

/-- No closedness hypothesis is needed: success holds even for arbitrary
    interpretations of atoms in branches the evaluator did not visit. -/
theorem closed_claim_sound (p : Property) (run : Exec) (table : Table env lits)
    (valid : WellFormed p) (h : eval_property p lits run = ok (.Ok true)) : Holds env p := by
  cases p <;> simp only [eval_property,core.result.Result.Insts.CoreOpsTry.branch] at h
  · simpa [Holds] using equationOk table run _ _ _ valid false h
  · simpa [Holds] using equationOk table run _ _ _ valid true h
  · simpa [Holds] using equationOk table run _ _ _ valid false h
  · obtain ⟨y,hy,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    simp at h
    obtain ⟨r,hr,h⟩ := splitBind h
    simp at h; subst r
    exact agreesOk valid.1 (eval_sound table run _ valid.2 hy) hr
