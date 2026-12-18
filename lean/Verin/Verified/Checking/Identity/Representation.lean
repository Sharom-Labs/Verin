module
public import Verin.Verified.Checking.Identity.Coefficients
import all Verin.Verified.Poly.RationalDivision
import all Verin.Verified.Poly.RationalReturn

/-! The representation boundary shared with the polynomial reader. -/
@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.identity
open verin_polynomials.multivariate
namespace Verin.Verified.Checking.Identity
open Poly (Exec)
open Poly.Multivariate Returned
variable {n : ℕ} {o : Order} {run : Exec}
variable {a b c d z : GaussianPolynomial}

abbrev Good (n : ℕ) (o : Order) (x : QS) := qRep n o (qValue n x) x

def Valid (n : ℕ) (o : Order) (p : GaussianPolynomial) :=
  Good n o p.real ∧ Good n o p.imaginary

def poly (n : ℕ) (p : GaussianPolynomial) : GPoly n := combine (qValue n p.real) (qValue n p.imaginary)

def Represents (n : ℕ) (o : Order) (p : GaussianPolynomial) (v : GPoly n) :=
  Valid n o p ∧ poly n p = v

theorem unpack {x : QS} {v : RatPoly n} (h : qRep n o v x) :
    Good n o x ∧ qValue n x = v := by
  have eq := h.2.2.2
  subst v; exact ⟨h,rfl⟩

theorem pack {u v : RatPoly n} {x y : QS} (hx : qRep n o u x) (hy : qRep n o v y) :
    Represents n o ⟨x,y⟩ (combine u v) := by
  obtain ⟨cx,ex⟩ := unpack hx
  obtain ⟨cy,ey⟩ := unpack hy
  exact ⟨⟨cx,cy⟩,by simp [poly,ex,ey]⟩

theorem zeroTest {x : QS} (hx : Good n o x) :
    rational.MultivariateRationalPolynomial.is_zero x = ok (decide (qValue n x = 0)) := by
  have test : x.terms.val = [] ↔ qValue n x = 0 := by
    constructor
    · intro e; simp [qValue,e,sparse]
    · intro zero; by_contra ne
      obtain ⟨t,ts,ht⟩ := List.exists_cons_of_ne_nil ne
      have can := hx.2.2.1
      rw [ht] at can
      have mem := (canonicalLeading can).1.1
      unfold qValue at zero; rw [ht] at zero; simp [zero] at mem
  simp [rational.MultivariateRationalPolynomial.is_zero,alloc.vec.Vec.is_empty,← test]

theorem pairZero (ha : Valid n o a) :
    GaussianPolynomial.is_zero a = ok (decide (poly n a = 0)) := by
  by_cases h : qValue n a.real = 0 <;>
    simp [GaussianPolynomial.is_zero,zeroTest ha.1,zeroTest ha.2,poly,combine_zero,h]

theorem rationalClone (x : QS) : rational.MultivariateRationalPolynomial.Insts.CoreCloneClone.clone x = ok x :=
  cloneSelf x

theorem pairClone (x : GaussianPolynomial) : GaussianPolynomial.Insts.CoreCloneClone.clone x = ok x := by
  simp [GaussianPolynomial.Insts.CoreCloneClone.clone,rationalClone]

/-- Follow a returning `?` in a checker over `PolynomialError`. -/
macro "pair_return " x:ident "," hx:ident " from " h:ident : tactic =>
  `(tactic| (obtain ⟨$x,$hx,$h⟩ := passed $h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]); simp only [bind_ok] at $h:ident))
