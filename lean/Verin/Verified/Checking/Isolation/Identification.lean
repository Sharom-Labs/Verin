module
public import Verin.Verified.Checking.Isolation.Complete
public import Verin.Verified.Checking.Isolation.Bounds
public import Verin.Verified.Checking.Isolation.Tower
import all Verin.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.solutions verin_checking.core.closed
open verin_checking.core.gaussian verin_checking.core.identity
open verin_arithmetic.rational Polynomial
namespace Verin.Verified.Checking.Isolation
open Returned Claim Solutions
variable {env : Environment} {run : Poly.Exec} {lits : LitTable}
open verin_checking.core.isolation

/-- Derivations of real bounds. Each arithmetic premise is an actual
return of the extracted check, not a guarantee about interval search. -/
inductive Enclosed (run : Poly.Exec) : ℝ → Box → Prop
  | literal {q : Rational} (normal : Normal q) : Enclosed run (val q) ⟨q,q⟩
  | indexed {env r} (one : Singleton (realPoly env r.1) r.2) (normal : NormalBox r.2) :
      Enclosed run (pick env r) r.2
  | sum {x y a b c} (u : Enclosed run x a) (v : Enclosed run y b) (normal : NormalBox c)
      (h : verin_checking.core.isolation.sum a b c run = ok (.Ok true)) : Enclosed run (x+y) c
  | product {x y a b c} (u : Enclosed run x a) (v : Enclosed run y b) (normal : NormalBox c)
      (h : verin_checking.core.isolation.product a b c run = ok (.Ok true)) : Enclosed run (x*y) c
  | inverse {x a c} (u : Enclosed run x a) (normal : NormalBox c)
      (h : Inverse run a c) : Enclosed run x⁻¹ c
  | radical {x a c} (u : Enclosed run x a) (normal : NormalBox c)
      (h : verin_checking.core.isolation.radical a c run = ok (.Ok true)) : Enclosed run (Real.sqrt x) c

theorem Enclosed.sound {x : ℝ} {a : Box} (h : Enclosed run x a) : NormalBox a ∧ In a x := by
  induction h with
  | literal nq => exact ⟨⟨nq,nq⟩,le_rfl,le_rfl⟩
  | indexed one na => exact ⟨na,(picked one).1.1⟩
  | sum _ _ nc h u v => exact ⟨nc,sum_sound u.1 v.1 nc h u.2 v.2⟩
  | product _ _ nc h u v => exact ⟨nc,product_sound u.1 v.1 nc h u.2 v.2⟩
  | inverse _ nc h u => exact ⟨nc,(h.sound u.1 nc u.2).2⟩
  | radical _ nc h u => exact ⟨nc,(radical_sound u.1 nc h u.2).2⟩

/-- The decoder labels each nonzero cofactor's generator: either a
principal rational power raised to its denominator, or a certified
indexed root inserted into its defining polynomial. -/
inductive Generator (env : Environment) (g : ClosedKind) : Prop
  | inverse {x : ℝ} {run a c} (u : Enclosed run x a) (normal : NormalBox c)
      (h : Inverse run a c) (decode : source env g = .number ((x : ℂ) * (x : ℂ)⁻¹ - 1)) : Generator env g
  | power {x : ℂ} {n d : ℕ} (hd : d ≠ 0)
      (decode : source env g = .number ((x ^ ((n : ℂ) / d)) ^ d - x ^ n)) : Generator env g
  | root {r : Row} (one : Singleton (realPoly env r.1) r.2)
      (decode : source env g = .number ((polynomial env r.1).eval (pick env r))) : Generator env g

theorem Generator.zero {g : ClosedKind} (h : Generator env g) : source env g = .number 0 := by
  cases h with
  | inverse u nc h dec =>
    have nz : (_ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.sound u.sound.1 nc u.sound.2).1
    rwa [mul_inv_cancel₀ nz,sub_self] at dec
  | power hd dec => rwa [radical_relation _ _ _ hd] at dec
  | root one dec => rwa [← complexify,lift_eval,(picked one).2,Complex.ofReal_zero] at dec

def Triangular (env : Environment) : Combination → Prop
  | .Zero _ => True
  | .Pad i t => (∃ z, env.atom i = some z) ∧ Triangular env t
  | .Plus g u t => Valid g ∧ Valid u ∧ Generator env g ∧
      (∃ z, source env u = .number z) ∧ Triangular env t

theorem Triangular.onCase {c : Combination} (h : Triangular env c) : OnCase env c := by
  induction c with
  | Zero => trivial
  | Pad _ _ ih => exact ⟨h.1,ih h.2⟩
  | Plus _ _ _ ih =>
    obtain ⟨vg,vu,g,u,t⟩ := h
    exact ⟨vg,vu,g.zero,u,ih t⟩

theorem linear_minimal {p : Coeffs} {c : Combination} {e : ClosedKind} {z : ℂ} {width : Usize}
    (table : Table env lits) (valid : Valid e) (value : source env e = .number z)
    (relations : Triangular env c) (h : annuls width p e c lits run = ok (.Ok true))
    (linear : (rationalPoly env p).degree = 1) :
    let q := rationalPoly env p
    q * C q.leadingCoeff⁻¹ = minpoly ℚ z :=
  minimal_sound table valid value relations.onCase h (irreducible_of_degree_eq_one linear)

/-- A tower witness for an expression in the selected root's box. The
separate environments permit independent literal tables on the two sides. -/
structure Located (run : Poly.Exec) (q : ℝ[X]) (a : Box) (x : ℝ) : Prop where
  checked : ∃ (env : Environment) (lits : LitTable) (p : Coeffs) (c : Combination)
      (width : Usize) (e : ClosedKind) (b : Box),
    Table env lits ∧ Valid e ∧ source env e = .number x ∧ Triangular env c ∧
    annuls width p e c lits run = ok (.Ok true) ∧ realPoly env p = q ∧
    Enclosed run x b ∧ verin_checking.core.isolation.contains a b run = ok (.Ok true)

variable {a : Box} {q : ℝ[X]} {x y : ℝ}

theorem Located.sound (h : Located run q a x) (na : NormalBox a) : In a x ∧ q.eval x = 0 := by
  obtain ⟨env,lits,p,c,w,e,b,table,valid,v,tri,check,rfl,enc,sub⟩ := h.checked
  have z := annuls_sound table valid v tri.onCase check
  rw [rational_eval,← complexify,lift_eval,Complex.ofReal_eq_zero] at z
  exact ⟨contains_sound na enc.sound.1 sub enc.sound.2,z⟩

theorem identifies {r : Row} (one : Singleton (realPoly env r.1) r.2) (na : NormalBox r.2)
    (h : Located run (realPoly env r.1) r.2 x) : x = pick env r :=
  one.unique.unique (h.sound na) ⟨(picked one).1.1,(picked one).2⟩

theorem to_root_sound {p : Coeffs} {c : S} (table : Table env lits) (na : NormalBox a)
    (h : isolate p c a lits run = ok (.Ok true)) (left : Located run (realPoly env p) a x)
    (right : Located run (realPoly env p) a y) : x = y :=
  (isolate_sound table na h).unique.unique (left.sound na) (right.sound na)
