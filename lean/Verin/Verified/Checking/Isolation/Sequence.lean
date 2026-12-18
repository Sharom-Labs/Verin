module
public import Verin.Verified.Checking.Isolation.Real
import all Verin.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.solutions verin_checking.core.closed
open verin_checking.core.gaussian verin_checking.core.identity
open verin_arithmetic.rational Polynomial
namespace Verin.Verified.Checking.Isolation
open Returned Claim Solutions
variable {env : Environment} {run : Poly.Exec} {lits : LitTable}
open verin_checking.core.isolation

abbrev H := verin_checking.core.solutions.Dual
abbrev S := verin_checking.core.isolation.Chain

def polys (env : Environment) : S → List ℝ[X]
  | .End => []
  | .Step q _ t => realPoly env q :: polys env t

def front (env : Environment) : S → ℝ[X]
  | .End => 0
  | .Step q _ _ => realPoly env q

structure Tail (env : Environment) (p : ℝ[X]) (t : S) (out : GaussianPolynomial) : Prop where
  good : GoodPair 1#usize out
  value : ∀ x : ℝ, evalPair 1#usize (atRoot env x) out = Complex.ofReal ((front env t).eval x)
  lt : (front env t).degree < p.degree
  chain : Verin.Theory.Sturm.Chain p (front env t) (p :: polys env t)

set_option maxHeartbeats 1400000 in
theorem sequence_sound {p : Coeffs} {o : H} {c : S} {out : GaussianPolynomial}
    (table : Table env lits) (spec : HornerSpec env true (polynomial env p) o)
    (h : verin_checking.core.isolation.sequence o c lits run = ok (.Ok out)) :
    Tail env (realPoly env p) c out := by
  induction c generalizing p o out with
  | End =>
    obtain ⟨np,_⟩ := degree_real spec
    rw [verin_checking.core.isolation.sequence] at h
    simp only [zero_mk,bind_ok] at h
    obtain ⟨z,hz,h⟩ := splitBind h
    simp at h; subst out
    have ng : Canonical gZero := ⟨gZero_b.1.1,gZero_b.2.1⟩
    refine ⟨(constant_ok (env := env) ng hz).1,?_,?_,.last np⟩
    · intro x; rw [(constant_ok (env := atRoot env x) ng hz).2,gZero_v]; simp [front]
    · simp [front,degree_eq_natDegree np]
  | Step q k t ih =>
    rw [verin_checking.core.isolation.sequence] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    pair_return b,hb from h
    split at h
    · simp at h
    rename_i lt
    pair_return r,hr from h
    pair_return u,hu from h
    pair_return s,hs from h
    pair_return m,hm from h
    obtain _ | m := m
    · simp at h
    simp only at h
    obtain ⟨ok,he,h⟩ := splitBind h
    cases ok <;> simp at h
    subst out
    have cq := horner_sound table hb
    have ck := horner_sound table hu
    have tail := ih cq hr
    obtain ⟨np,dp⟩ := degree_real spec
    obtain ⟨nq,dq⟩ := degree_real cq
    have eq : realPoly env p + front env t = realPoly env q * realPoly env k := by
      apply Polynomial.funext; intro x
      have add := (algebra 1#usize (atRoot env x)).sum spec.vp tail.good hs
      have mul := (algebra 1#usize (atRoot env x)).product cq.vp ck.vp hm
      have e := (concrete (atRoot env x) run).equal add.1 mul.1 he
      change evalPair _ _ s = evalPair _ _ m at e
      rw [add.2,mul.2,tail.value x,(spec.values x).1,(cq.values x).1,(ck.values x).1,
        ← complexify,← complexify,← complexify,lift_eval,lift_eval,lift_eval] at e
      apply Complex.ofReal_injective
      simpa only [eval_add,eval_mul,Complex.ofReal_add,Complex.ofReal_mul] using e
    refine ⟨cq.vp,?_,?_,.step np nq 1 zero_lt_one ?_ tail.lt tail.chain⟩
    · intro x; rw [(cq.values x).1,← complexify,lift_eval]; rfl
    · rw [front,degree_eq_natDegree nq,degree_eq_natDegree np,dp,dq]
      exact WithBot.coe_lt_coe.mpr (by scalar_tac)
    · refine ⟨-realPoly env k,?_⟩
      rw [front,map_one,one_mul,mul_neg,← eq]; ring
