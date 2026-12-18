module
public import Verin.Verified.Checking.Isolation.Identification
import all Verin.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.solutions verin_checking.core.closed
open verin_checking.core.gaussian verin_checking.core.identity
open verin_arithmetic.rational Polynomial
namespace Verin.Verified.Checking.Isolation
open Returned Claim Solutions
variable {env : Environment} {run : Poly.Exec} {lits : LitTable}
open verin_checking.core.isolation
open scoped ComplexConjugate

/-- Projection search proposes s. The checked identity at (z,conj z)
is (z−conj z)·s(z+conj z)=0. The hypotheses bind the target and
cofactors to this pair, not to the output of the Newton-sum algorithm. -/
theorem projection_sound {c : Combination} {d : ClosedKind} {s : Coeffs} {z : ℂ}
    (table : Table env lits) (valid : Valid d) (nonreal : z.im ≠ 0)
    (target : source env d = .number ((z - conj z) * (polynomial env s).eval (z + conj z)))
    (roots : OnCase env c) (h : residual 2#usize d c lits run = ok (.Ok true)) :
    (realPoly env s).eval (2*z.re) = 0 := by
  simp only [verin_checking.core.solutions.residual,core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return t,ht from h
  obtain ⟨vt,et⟩ := combination_zero table roots ht
  have eq := (expand_sound (l := .Value d) (r := .Value t) table valid vt h 0).mpr
    (show sourceDenotation env t = some 0 by rw [sourceDenotation,et,numeric])
  change sourceDenotation env d = some 0 at eq
  rw [sourceDenotation,target,numeric,Option.some.injEq] at eq
  have nz : z - conj z ≠ 0 := sub_ne_zero.mpr fun e => nonreal (Complex.conj_eq_iff_im.mp e.symm)
  have zero := (mul_eq_zero.mp eq).resolve_left nz
  rw [Complex.add_conj,← complexify,lift_eval,Complex.ofReal_eq_zero] at zero
  exact zero

/-- No inference from overlapping real projections. This theorem is
conditional on the two rectangles actually enclosing their roots. -/
theorem transition_sound {a b hull : Box} {z w : ℂ} {s : Coeffs} {t : S}
    (table : Table env lits) (na : NormalBox a) (nb : NormalBox b) (nh : NormalBox hull)
    (signs : 0 < z.im ∧ w.im < 0) (ha : Strict a z.im) (hb : Strict b (-w.im))
    (sep : separated a b run = ok (.Ok true))
    (left : In hull (2*z.re) ∧ (realPoly env s).eval (2*z.re) = 0)
    (right : In hull (2*w.re) ∧ (realPoly env s).eval (2*w.re) = 0)
    (count : isolate s t hull lits run = ok (.Ok true)) :
    z.re = w.re ∧ |z.im| < |w.im| := by
  have same := (isolate_sound table nh count).unique.unique left right
  rw [abs_of_pos signs.1,abs_of_neg signs.2]
  exact ⟨by linarith,separated_sound na nb sep ha hb⟩

/-- The only other tie is within a conjugate pair. Mirroring the box
puts the conjugate in the second box; uniqueness identifies it. -/
theorem mirror_sound {z w : ℂ} {p : ℂ[X]} {region : Set ℂ}
    (neg : z.im < 0) (mirror : conj z ∈ region) (realCoeffs : ∀ u, p.IsRoot u → p.IsRoot (conj u))
    (hz : p.IsRoot z) (hw : w ∈ region ∧ p.IsRoot w)
    (one : ∃! x, x ∈ region ∧ p.IsRoot x) :
    z.re = w.re ∧ |z.im| = |w.im| ∧ z.im < w.im := by
  have eq := one.unique hw ⟨mirror,realCoeffs z hz⟩
  rw [eq]; simp; linarith
