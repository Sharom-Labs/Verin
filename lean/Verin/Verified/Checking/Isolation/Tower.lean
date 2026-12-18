module
public import Verin.Verified.Checking.Isolation.Real
public import Verin.Verified.Checking.Solutions.Ideal
import all Verin.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.solutions verin_checking.core.closed
open verin_checking.core.gaussian verin_checking.core.identity
open verin_arithmetic.rational Polynomial
namespace Verin.Verified.Checking.Isolation
open Returned Claim Solutions
variable {env : Environment} {run : Poly.Exec} {lits : LitTable}
open verin_checking.core.isolation

/-- The tower is presented by triangular equations. Reduction is checked
by a sum of multiples of these equations, not a test of proximity or
linear independence of the power basis. The relation is valid even if
the actual generators are algebraically dependent. -/
theorem radical_relation (x : ℂ) (n d : ℕ) (hd : d ≠ 0) :
    (x ^ ((n : ℂ) / d)) ^ d - x ^ n = 0 := by
  rw [← Complex.cpow_mul_nat,div_mul_cancel₀ _ (by exact_mod_cast hd),Complex.cpow_natCast,sub_self]

def rationalPoly (env : Environment) : Coeffs → ℚ[X]
  | .Last i => C (env.literal i)
  | .More i t => C (env.literal i) + X * rationalPoly env t

theorem rational_eval (env : Environment) (p : Coeffs) (z : ℂ) :
    aeval z (rationalPoly env p) = (polynomial env p).eval z := by
  induction p <;> simp_all [rationalPoly,polynomial]

variable {p : Coeffs} {c : Combination} {e : ClosedKind} {z : ℂ} {width : Usize}

theorem annuls_sound (table : Table env lits) (valid : Valid e)
    (value : source env e = .number z) (relations : OnCase env c)
    (h : annuls width p e c lits run = ok (.Ok true)) :
    aeval z (rationalPoly env p) = 0 := by
  simp only [annuls,core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return o,ho from h
  obtain ⟨v,hv,h⟩ := splitBind h
  obtain ⟨r,hr,h⟩ := splitBind h
  have ev : v.val = [e] := by simp [verin_polynomials.core.slice.raw.from_ref] at hv; subst v; simp
  have spec := horner_sound table ho
  have es : assign env v = atRoot env z := by
    unfold assign atRoot
    congr 1; funext i
    by_cases h0 : i.val = 0
    · simp [ev,h0,sourceDenotation,value,numeric]
    · simp [ev,h0]
  have zero := residual_sound table spec.valid (by simpa [ev] using valid : ∀ y ∈ v.val, Valid y)
    (by simp [ev,value]) hr relations h
  rw [es,sourceDenotation,(spec.values z).2.2,numeric,Option.some.injEq] at zero
  rw [rational_eval,zero]

/-- The factor-structure checker supplies the irreducibility premise.
The primitive integral representative is monicized over the rationals. -/
theorem minimal_sound (table : Table env lits) (valid : Valid e)
    (value : source env e = .number z) (relations : OnCase env c)
    (h : annuls width p e c lits run = ok (.Ok true))
    (irr : Irreducible (rationalPoly env p)) :
    let q := rationalPoly env p
    q * C q.leadingCoeff⁻¹ = minpoly ℚ z :=
  minpoly.eq_of_irreducible irr (annuls_sound table valid value relations h)
