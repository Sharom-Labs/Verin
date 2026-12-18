module
public import Verin.Verified.Checking.Solutions.Horner
public import Verin.Verified.Checking.Algebra.Certificates
import all Verin.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.solutions verin_checking.core.closed
open verin_checking.core.gaussian verin_checking.core.identity
namespace Verin.Verified.Checking.Solutions
open Returned Claim
variable {env : Environment} {run : Poly.Exec} {lits : LitTable} {e r : ClosedKind}

open Polynomial verin_checking.core.algebra
abbrev cert := ExactRing.Insts.Verin_checkingCoreAlgebraCertificateAlgebraGaussianPolynomial

/-- The Stage 4b cofactor theorem needs an exact equality test in
    addition to the reading algebra. Here it is proved, not assumed. -/
def concrete (env : Environment) (run : Poly.Exec) :
    Algebra.CertificateSpec cert run env (evalPair 1#usize env) where
  reading := {
    valid := GoodPair 1#usize
    zero := fun p => Identity.poly 1 p = 0
    zero_value := (algebra 1#usize env).zero_value
    constant := (algebra 1#usize env).constant
    atom := (algebra 1#usize env).atom
    zero_test := (algebra 1#usize env).zero_test
    one_test := (algebra 1#usize env).one_test
    sum := (algebra 1#usize env).sum
    product := (algebra 1#usize env).product
    power := (algebra 1#usize env).power }
  equal := by
    intro p q vp vq h
    simp only [ExactRing.Insts.Verin_checkingCoreAlgebraCertificateAlgebraGaussianPolynomial.equal] at h
    obtain ⟨d,hd,h⟩ := splitBind h
    cases d with
    | Err => simp at h
    | Ok d =>
      have diff := Identity.subtract (n := (1#usize).val) (o := Lex) vp vq hd
      have zero := ((algebra 1#usize env).zero_test diff.1 h).mp rfl
      change Identity.poly (1#usize).val d = 0 at zero
      rw [diff.2,sub_eq_zero] at zero
      rw [evalPair,evalPair,zero]

variable {w : Witness} {n : Usize}

set_option maxHeartbeats 1500000 in
theorem count_sound (table : Table env lits) (valid : Valid e)
    (h : count e w lits run = ok (.Ok n)) :
    let p := polynomial env w.p
    p ≠ 0 ∧ p.roots.toFinset.card = n.val ∧
    ∀ z : ℂ, sourceDenotation (atRoot env z) e = some (p.eval z) := by
  dsimp only
  simp only [count,core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return p,hp from h
  pair_return same,he from h
  cases same <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h
  · simp at h
  pair_return g,hg from h
  pair_return a,ha from h
  pair_return b,hb from h
  pair_return s,hs from h
  pair_return t,ht from h
  pair_return result,hr from h
  obtain _ | ok := result
  · simp at h
  cases ok <;> simp at h
  split at h
  case isFalse => simp at h
  obtain ⟨m,hm,h⟩ := splitBind h
  simp at h; subst n
  have sz : m.val = p.degree.val - g.degree.val := by
    have u := UScalar.sub_equiv p.degree g.degree; rw [hm] at u; have := u.2.1; omega
  have cp := horner_sound table hp
  have cg := horner_sound table hg
  have ca := horner_sound table ha
  have cb := horner_sound table hb
  have cs := horner_sound table hs
  have ct := horner_sound table ht
  have eqs (z : ℂ) :
      (polynomial env w.p).eval z = (polynomial env w.g).eval z * (polynomial env w.a).eval z ∧
      (polynomial env w.p).derivative.eval z = (polynomial env w.g).eval z * (polynomial env w.b).eval z ∧
      (polynomial env w.s).eval z * (polynomial env w.p).eval z +
        (polynomial env w.t).eval z * (polynomial env w.p).derivative.eval z = (polynomial env w.g).eval z := by
    obtain ⟨u,v,r⟩ := Algebra.gcd_cofactors_spec (concrete (atRoot env z) run)
      (c := ⟨p.p,p.d,g.p,a.p,b.p⟩) (bezout := some (s.p,t.p)) cp.vp cp.vd cg.vp ca.vp cb.vp
      (by rintro _ _ h'; cases h'; exact ⟨cs.vp,ct.vp⟩) hr
    rw [← (cp.values z).1,← (cp.values z).2.1,← (cg.values z).1,← (ca.values z).1,
      ← (cb.values z).1,← (cs.values z).1,← (ct.values z).1]
    exact ⟨u,v,r _ _ rfl⟩
  obtain ⟨np,dp⟩ := cp.degree rfl
  refine ⟨np,?_,?_⟩
  · rw [sz,← dp,← (cg.degree rfl).2]
    apply distinct_count (a := polynomial env w.a) (b := polynomial env w.b)
      (s := polynomial env w.s) (t := polynomial env w.t) np
    · apply Polynomial.funext; intro z; rw [eval_mul]; exact (eqs z).1
    · apply Polynomial.funext; intro z; rw [eval_mul]; exact (eqs z).2.1
    · apply Polynomial.funext; intro z; rw [eval_add,eval_mul,eval_mul]; exact (eqs z).2.2
  · intro z
    apply (expand_sound (l := .Value e) (r := .Value p.tree) (env := atRoot env z)
      table valid cp.valid he _).mpr
    change sourceDenotation (atRoot env z) p.tree = _
    rw [sourceDenotation,(cp.values z).2.2,numeric]
