module
public import Cedar.Verified.Checking.Claim.Seeds
public import Cedar.Verified.Checking.Claim.Evaluation
import all Cedar.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.claim cedar_checking.core.identity
open cedar_checking.core.closed cedar_checking.core.gaussian
open cedar_polynomials.multivariate
namespace Cedar.Verified.Checking.Claim
open Poly (Exec)
open Poly.Multivariate Returned Identity Reading

abbrev ops := cedar_checking.core.claim.Ring.Insts.Cedar_checkingCoreReadingReadingAlgebraGaussianPolynomial
abbrev Lex := monomial.MonomialOrder.Lexicographic
abbrev GoodPair (w : Usize) := Identity.Valid w.val Lex
open cedar_checking.core.reading (ReadingAlgebra)

variable {w : Usize} {run : Exec} {env : Environment}

theorem checked_ok {T : Type} {x : core.result.Result T cedar_polynomials.error.PolynomialError} {z : T}
    (h : checked x = ok (.Ok z)) : x = .Ok z := by
  cases x with
  | Ok v => simpa [checked] using h
  | Err e => cases e <;> simp [checked] at h

/-- Strip a `checked` call without assuming that a refusal returns an answer. -/
macro "claim_return " x:ident "," hx:ident " from " h:ident : tactic =>
  `(tactic| (obtain ⟨t,$hx,$h⟩ := splitBind $h; pair_return $x,ht from $h; rw [checked_ok ht] at $hx:ident))

theorem constant_ok {g : Gaussian} {p : GaussianPolynomial} (hg : Canonical g)
    (h : ops.constant w g = ok p) : GoodPair w p ∧ evalPair w env p = denote g := by
  simp only [cedar_checking.core.claim.Ring.Insts.Cedar_checkingCoreReadingReadingAlgebraGaussianPolynomial.constant] at h
  obtain ⟨r,hr,h⟩ := splitBind h
  obtain ⟨i,hi,h⟩ := splitBind h
  simp at h; subst p
  have c := Identity.pack (constantSeed hg.1 hr) (constantSeed hg.2 hi)
  exact ⟨c.1,by rw [evalPair,c.2,evalConstant]⟩

/-- Concrete instance of the reader laws. In particular no dictionary
    assumptions escape to the operation theorem. -/
def algebra (w : Usize) (env : Environment) : AlgebraSpec ops w env (evalPair w env) where
  valid := GoodPair w
  zero p := poly w.val p = 0
  zero_value p h := by simp [evalPair,h]
  constant := constant_ok
  atom := by
    intro i p h
    simp only [cedar_checking.core.claim.Ring.Insts.Cedar_checkingCoreReadingReadingAlgebraGaussianPolynomial.variable] at h
    obtain ⟨r,hr,h⟩ := splitBind h
    cases r <;> simp [rat_zero] at h
    obtain ⟨v,hv,h⟩ := splitBind h
    simp at h; subst p
    obtain ⟨lt,rep⟩ := variableSeed hr
    have z := constantSeed zero_normal.1 hv
    rw [zero_normal.2,map_zero] at z
    have a := Identity.pack rep z
    exact ⟨a.1,by rw [evalPair,a.2,evalVariable]⟩
  zero_test := by
    intro p b hp h
    simp [cedar_checking.core.claim.Ring.Insts.Cedar_checkingCoreReadingReadingAlgebraGaussianPolynomial.zero_polynomial,pairZero hp] at h
    subst b; simp
  one_test := by intro p hp h; simp [cedar_checking.core.claim.Ring.Insts.Cedar_checkingCoreReadingReadingAlgebraGaussianPolynomial.one_polynomial] at h
  sum := by
    intro x y z run hx hy h
    simp only [cedar_checking.core.claim.Ring.Insts.Cedar_checkingCoreReadingReadingAlgebraGaussianPolynomial.sum] at h
    obtain ⟨r,hr,h⟩ := splitBind h
    rw [checked_ok h] at hr
    have a := Identity.add hx hy hr
    exact ⟨a.1,by rw [evalPair,a.2,map_add];rfl⟩
  product := by
    intro x y z run hx hy h
    simp only [cedar_checking.core.claim.Ring.Insts.Cedar_checkingCoreReadingReadingAlgebraGaussianPolynomial.product,core.result.Result.Insts.CoreOpsTry.branch] at h
    claim_return v,hv from h
    simp at h; subst z
    have a := Identity.multiply hx hy hv
    exact ⟨a.1,by rw [evalPair,a.2,map_mul];rfl⟩
  power := by
    intro x y k run hx h
    simp only [cedar_checking.core.claim.Ring.Insts.Cedar_checkingCoreReadingReadingAlgebraGaussianPolynomial.natural_power,core.result.Result.Insts.CoreOpsTry.branch,one_mk,bind_ok] at h
    split at h
    · rename_i e; subst k
      obtain ⟨v,hv,h⟩ := splitBind h
      simp at h; subst y
      simpa [gOne_v] using constant_ok (env := env) (w := w) (g := gOne) ⟨gOne_b.1.1,gOne_b.2.1⟩ hv
    · claim_return v,hv from h
      simp at h; subst y
      have a := (positivePower hx hv).2
      exact ⟨a.1,by rw [evalPair,a.2,map_pow];rfl⟩
