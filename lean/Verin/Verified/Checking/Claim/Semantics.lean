module
public import Verin.Verified.Checking.Claim.Algebra

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.claim verin_checking.core.identity
open verin_checking.core.closed verin_checking.core.gaussian
open verin_polynomials.multivariate
namespace Verin.Verified.Checking.Claim
open Poly (Exec)
open Poly.Multivariate Returned Identity Reading
open verin_checking.core.reading (Restrictions)

abbrev LitTable := Aeneas.Std.Slice verin_arithmetic.rational.Rational

/-- Partial denotation of a subject with strict disequality guards. -/
def States (env : Environment) : Subject → ℂ → Prop
  | .Value e, z => sourceDenotation env e = some z
  | .UnlessEqual s a b, z => States env s z ∧ ∃ x y,
      sourceDenotation env a = some x ∧ sourceDenotation env b = some y ∧ x ≠ y

def ValidSubject : Subject → Prop
  | .Value e => Checking.Valid e
  | .UnlessEqual s a b => ValidSubject s ∧ Checking.Valid a ∧ Checking.Valid b

structure Correct (w : Usize) (env : Environment) (f : Form) (meaning : ℂ → Prop)
    (required available : Prop) : Prop where
  top : GoodPair w f.top
  bottom : GoodPair w f.bottom
  domain : GoodPair w f.domain
  coverage : available → required
  strict : ∀ z, meaning z → required
  pole : evalPair w env f.domain ≠ 0 → evalPair w env f.bottom ≠ 0
  spec : ∀ z, available → (meaning z ↔ evalPair w env f.domain ≠ 0 ∧
    evalPair w env f.top / evalPair w env f.bottom = z)

variable {env : Environment} {i : Usize} {e other : ClosedKind}

private theorem containsDefined (h : contains e i = ok true) (defined : atomsDefined env e) :
    env.atom i ≠ none := by
  induction e with
  | Atom j => simp [contains] at h; subst j; exact defined
  | Binary op a b ia ib =>
    rw [contains] at h
    obtain ⟨z,hz,h⟩ := splitBind h
    cases z
    · exact ib h defined.2
    · exact ia hz defined.1
  | _ => simp [contains] at h

theorem coveredDefined (h : covered e other = ok true) (defined : atomsDefined env other) :
    atomsDefined env e := by
  induction e with
  | Atom j => rw [covered] at h; exact containsDefined h defined
  | Binary op a b ia ib =>
    rw [covered] at h
    obtain ⟨z,hz,h⟩ := splitBind h
    cases z
    · simp at h
    · exact ⟨ia hz,ib h⟩
  | _ => simp [covered,atomsDefined] at *
