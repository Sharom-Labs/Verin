module
public import Cedar.Verified.Checking.Reading.Meaning
import all Cedar.Verified.Checking.Gaussian

/-! The exact boundary between Stage 3b's reading rules and Stage 3a's
    representation. All laws are about *returning* calls of the extracted
    algebra dictionary; interruption or refusal proves nothing. -/
@[expose] public noncomputable section
open Aeneas Std Result cedar_arithmetic rational
open cedar_checking.core.gaussian cedar_checking.core.closed cedar_checking.core.reading
namespace Cedar.Verified.Checking.Reading
open Poly (Exec)

/-- An opaque atom is strict even when it does not survive in the polynomial. -/
def atomsDefined (env : Environment) : ClosedKind → Prop
  | .Atom i => env.atom i ≠ none
  | .Binary _ a b => atomsDefined env a ∧ atomsDefined env b
  | .Select c a b => atomsDefined env c ∧ atomsDefined env a ∧ atomsDefined env b
  | _ => True

def atomValue (env : Environment) (i : Usize) : ℂ := (env.atom i).getD 0

structure AlgebraSpec {A P : Type} (ops : ReadingAlgebra A P) (a : A)
    (env : Environment) (eval : P → ℂ) where
  valid : P → Prop
  zero : P → Prop
  zero_value : ∀ p, zero p → eval p = 0
  constant : ∀ {g p}, Canonical g → ops.constant a g = ok p → valid p ∧ eval p = denote g
  atom : ∀ {i p}, ops.«variable» a i = ok (some p) → valid p ∧ eval p = atomValue env i
  zero_test : ∀ {p b}, valid p → ops.zero_polynomial a p = ok b → (b = true ↔ zero p)
  one_test : ∀ {p}, valid p → ops.one_polynomial a p = ok true → eval p = 1
  sum : ∀ {x y z run}, valid x → valid y → ops.sum a x y run = ok (.Ok z) →
    valid z ∧ eval z = eval x + eval y
  product : ∀ {x y z run}, valid x → valid y → ops.product a x y run = ok (.Ok (some z)) →
    valid z ∧ eval z = eval x * eval y
  power : ∀ {x y n run}, valid x → ops.natural_power a x n run = ok (.Ok (some y)) →
    valid y ∧ eval y = eval x ^ n.val

/-- Domain conditions, including atoms, are not encoded by the quotient alone. -/
@[simp] def holds {P : Type} (v : P → ℂ) : Restrictions P → Prop
  | .Empty => True
  | .Both a b => holds v a ∧ holds v b
  | .Nonzero p r => v p ≠ 0 ∧ holds v r

@[simp] def nonzeroChecks {P : Type} (good : P → Prop) : Restrictions P → Prop
  | .Empty => True
  | .Both a b => nonzeroChecks good a ∧ nonzeroChecks good b
  | .Nonzero p r => good p ∧ nonzeroChecks good r

@[simp] def wellFormed {A P : Type} {ops : ReadingAlgebra A P} {a env v}
    (s : AlgebraSpec ops a env v) (r : Fraction P) : Prop :=
  s.valid r.numerator ∧ (s.valid r.denominator ∧ ¬s.zero r.denominator) ∧
    nonzeroChecks (fun p => s.valid p ∧ ¬s.zero p) r.restrictions

def fractionMeaning {P : Type} (v : P → ℂ) (defined : Prop) (r : Fraction P) : Meaning :=
  present ((defined ∧ holds v r.restrictions) ∧ v r.denominator ≠ 0)
    (v r.numerator / v r.denominator)

theorem passedSome {α β E F : Type} {x : Result (core.result.Result (Option α) E)}
    {k : core.result.Result (Option α) E → Result (core.result.Result (Option β) F)} {z : β}
    (h : Std.bind x k = ok (.Ok (some z)))
    (err : ∀ e, k (.Err e) ≠ ok (.Ok (some z)))
    (none : k (.Ok Option.none) ≠ ok (.Ok (some z))) :
    ∃ a, x = ok (.Ok (some a)) ∧ k (.Ok (some a)) = ok (.Ok (some z)) := by
  obtain ⟨a, ha, hk⟩ := passed h err
  cases a with
  | none => exact (none hk).elim
  | some a => exact ⟨a, ha, hk⟩

/-- Strip a successful Rust `?`, also excluding declines at `Option` sites. -/
macro "checking_return " x:ident "," hx:ident " from " h:ident : tactic =>
  `(tactic| obtain ⟨$x,$hx,$h⟩ := passed $h
    (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]))

macro "checking_some " x:ident "," hx:ident " from " h:ident : tactic =>
  `(tactic| obtain ⟨$x,$hx,$h⟩ := passedSome $h
    (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    (by simp))

end Cedar.Verified.Checking.Reading
