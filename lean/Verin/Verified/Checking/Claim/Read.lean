module
public import Verin.Verified.Checking.Claim.Semantics

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.claim verin_checking.core.identity
open verin_checking.core.closed verin_checking.core.gaussian
open verin_polynomials.multivariate
namespace Verin.Verified.Checking.Claim
open Poly (Exec)
open Poly.Multivariate Returned Identity Reading
open verin_checking.core.reading (Restrictions)
variable {w : Usize} {env : Environment} {run : Exec} {lits : LitTable}

theorem mulEval {x y z : GaussianPolynomial} (hx : GoodPair w x) (hy : GoodPair w y)
    (h : GaussianPolynomial.multiply x y run = ok (.Ok z)) : GoodPair w z ∧
      evalPair w env z = evalPair w env x * evalPair w env y := by
  have a := Identity.multiply hx hy h
  exact ⟨a.1,by rw [evalPair,a.2,map_mul]; rfl⟩

theorem collect_ok {rs : Restrictions GaussianPolynomial} {acc z : GaussianPolynomial}
    (good : nonzeroChecks (fun p => GoodPair w p ∧ poly w.val p ≠ 0) rs)
    (start : GoodPair w acc) (h : collect rs acc run = ok (.Ok z)) :
    GoodPair w z ∧ (evalPair w env z ≠ 0 ↔ evalPair w env acc ≠ 0 ∧ holds (evalPair w env) rs) := by
  induction rs generalizing acc z with
  | Empty => rw [collect] at h; simp at h; subst z; simp [start]
  | Both l r il ir =>
    rw [collect] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    pair_return mid,hm from h
    obtain ⟨vm,em⟩ := il good.1 start hm
    obtain ⟨vz,ez⟩ := ir good.2 vm h
    exact ⟨vz,by rw [ez,em,holds,and_assoc]⟩
  | Nonzero p tail ih =>
    rw [collect] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    claim_return mid,hm from h
    obtain ⟨vm,em⟩ := mulEval (env := env) start good.1.1 hm
    obtain ⟨vz,ez⟩ := ih good.2 vm h
    exact ⟨vz,by rw [ez,em,mul_ne_zero_iff,holds,and_assoc]⟩

theorem read_ok {e other : ClosedKind} {f : Form} (table : Table env lits)
    (valid : Checking.Valid e) (h : verin_checking.core.claim.read w e other lits run = ok (.Ok f)) :
    Correct w env f (fun z => sourceDenotation env e = some z)
      (atomsDefined env e) (atomsDefined env other) := by
  simp only [verin_checking.core.claim.read,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨b,hb,h⟩ := splitBind h
  cases b
  · simp at h
  simp only [ite_true] at h
  pair_return opt,hr from h
  obtain _ | r := opt
  · simp at h
  simp only [bind_ok,pairClone] at h
  pair_return d,hd from h
  simp at h; subst f
  obtain ⟨wf,dm,ev⟩ := reading_spec (algebra w env) table e valid run hr
  obtain ⟨vd,ed⟩ := collect_ok (env := env) (w := w) (rs := r.restrictions) wf.2.2 wf.2.1.1 hd
  refine ⟨wf.1,wf.2.1.1,vd,coveredDefined hb,fun z eq => (dm.mp (by rw [eq];simp)).1,
    fun nz => (ed.mp nz).1,?_⟩
  intro z avail
  have atom := coveredDefined hb avail
  constructor
  · intro eq
    have defn := dm.mp (by rw [eq];simp)
    exact ⟨ed.mpr defn.2,Option.some.inj ((ev defn).symm.trans eq)⟩
  · rintro ⟨nz,rfl⟩; exact ev ⟨atom,ed.mp nz⟩
