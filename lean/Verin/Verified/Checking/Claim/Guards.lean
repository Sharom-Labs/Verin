module
public import Verin.Verified.Checking.Claim.Read

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.claim verin_checking.core.identity
open verin_checking.core.closed verin_checking.core.gaussian
open verin_polynomials.multivariate
namespace Verin.Verified.Checking.Claim
open Poly (Exec)
open Poly.Multivariate Returned Identity Reading
variable {w : Usize} {env : Environment} {run : Exec} {lits : LitTable}

def root : Subject → ClosedKind
  | .Value e => e
  | .UnlessEqual s _ _ => root s

theorem root_ok (s : Subject) : verin_checking.core.claim.value s = ok (root s) := by
  induction s with
  | Value e => rw [verin_checking.core.claim.value,root]
  | UnlessEqual s a b ih => rw [verin_checking.core.claim.value,root]; exact ih

set_option maxHeartbeats 1000000 in
theorem inspect_ok {s : Subject} {other : ClosedKind} {f : Form} (table : Table env lits)
    (valid : ValidSubject s) (h : inspect w s other lits run = ok (.Ok f)) :
    Correct w env f (States env s) (atomsDefined env (root s)) (atomsDefined env other) := by
  induction s generalizing f with
  | Value e =>
    rw [inspect] at h
    simpa [States,root,show States env (.Value e) = (fun z => sourceDenotation env e = some z) from rfl]
      using read_ok table valid h
  | UnlessEqual s l r ih =>
    rw [inspect] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    pair_return x,hx from h
    pair_return a,ha from h
    pair_return b,hb from h
    claim_return d,hd from h
    claim_return g,hg from h
    claim_return u,hu from h
    claim_return v,hv from h
    simp at h; subst f
    have cx := ih valid.1 hx
    have ca := read_ok table valid.2.1 ha
    have cb := read_ok table valid.2.2 hb
    have diff := crossDifference ca.top ca.bottom cb.top cb.bottom hd
    obtain ⟨vg,eg⟩ := mulEval (env := env) ca.domain cb.domain hg
    obtain ⟨vu,eu⟩ := mulEval (env := env) vg diff.1 hu
    obtain ⟨vv,ev⟩ := mulEval (env := env) cx.domain vu hv
    have dom : evalPair w env v ≠ 0 ↔ evalPair w env x.domain ≠ 0 ∧
        (evalPair w env a.domain ≠ 0 ∧ evalPair w env b.domain ≠ 0) ∧ evalPair w env d ≠ 0 := by
      rw [ev,eu,eg,mul_ne_zero_iff,mul_ne_zero_iff,mul_ne_zero_iff]
    refine ⟨cx.top,cx.bottom,vv,cx.coverage,fun z hz => cx.strict z hz.1,fun nz => cx.pole (dom.mp nz).1,?_⟩
    intro z avail
    have test := differenceNonzero ca.top ca.bottom cb.top cb.bottom hd (point w env)
    constructor
    · rintro ⟨hz,p,q,hp,hq,ne⟩
      obtain ⟨nx,ex⟩ := (cx.spec z avail).mp hz
      obtain ⟨na,rfl⟩ := (ca.spec p avail).mp hp
      obtain ⟨nb,rfl⟩ := (cb.spec q avail).mp hq
      exact ⟨dom.mpr ⟨nx,⟨na,nb⟩,(test (ca.pole na) (cb.pole nb)).mpr ne⟩,ex⟩
    · rintro ⟨nz,eq⟩
      obtain ⟨nx,⟨na,nb⟩,nd⟩ := dom.mp nz
      exact ⟨(cx.spec z avail).mpr ⟨nx,eq⟩,_,_,(ca.spec _ avail).mpr ⟨na,rfl⟩,
        (cb.spec _ avail).mpr ⟨nb,rfl⟩,(test (ca.pole na) (cb.pole nb)).mp nd⟩
