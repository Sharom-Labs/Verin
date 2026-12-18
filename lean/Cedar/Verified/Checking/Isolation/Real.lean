module
public import Cedar.Verified.Checking.Solutions.Count
public import Cedar.Rules.RootIsolation
import all Cedar.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.solutions cedar_checking.core.closed
open cedar_checking.core.gaussian cedar_checking.core.identity
open cedar_arithmetic.rational Polynomial
namespace Cedar.Verified.Checking.Isolation
open Returned Claim Solutions
variable {env : Environment} {run : Poly.Exec} {lits : LitTable}

/-- Real form of the same constant-first literal table used for the
complex Bézout and identity checks. -/
def realPoly (env : Environment) : Coeffs → ℝ[X]
  | .Last i => C (env.literal i : ℝ)
  | .More i t => C (env.literal i : ℝ) + X * realPoly env t

theorem complexify (env : Environment) (p : Coeffs) :
    (realPoly env p).map Complex.ofRealHom = polynomial env p := by
  induction p <;> simp_all [realPoly,polynomial]

theorem lift_eval (p : ℝ[X]) (x : ℝ) :
    (p.map Complex.ofRealHom).eval (x : ℂ) = Complex.ofReal (p.eval x) := by
  exact eval_map_apply (p := p) Complex.ofRealHom x

theorem degree_real {p : Coeffs} {o : cedar_checking.core.solutions.Dual}
    (spec : HornerSpec env true (polynomial env p) o) :
    realPoly env p ≠ 0 ∧ (realPoly env p).natDegree = o.degree.val := by
  obtain ⟨ne,d⟩ := spec.degree rfl
  rw [← complexify] at ne d
  exact ⟨fun e => ne (by rw [e,Polynomial.map_zero]),
    (natDegree_map_eq_of_injective (f := Complex.ofRealHom) Complex.ofReal_injective _).symm.trans d⟩
