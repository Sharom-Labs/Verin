module
public import Verin.Verified.Checking.Euler.Read

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.euler verin_checking.core.identity
open verin_checking.core.gaussian
namespace Verin.Verified.Checking.Euler
open Poly (Exec)
open Returned Claim
variable {w : Usize} {run : Exec} {ρ : ℕ → ℂ} {d : Gaussian}
open Reading (fractionMeaning present)

structure Represents (w : Usize) (env : Environment) (f : Form) (states : ℂ → Prop) : Prop where
  top : GoodPair w f.top
  bottom : GoodPair w f.bottom
  domain : GoodPair w f.domain
  unit : GoodPair w f.unit
  nz : evalPair w env f.unit ≠ 0
  pole : evalPair w env f.domain ≠ 0 → evalPair w env f.bottom ≠ 0
  spec : ∀ z, states z ↔ evalPair w env f.domain ≠ 0 ∧
    evalPair w env f.top / evalPair w env f.bottom = z

/-- The fraction represents exactly the source values off the obstruction
    locus. The extra unit supplied for clearing coordinates cannot vanish. -/
theorem euler_read_spec {e : Term} {f : Form} (hd : denote d ≠ 0) (vd : Canonical d)
    (he : validTerm e) (ρ : ℕ → ℂ) (h : form w d e run = ok (.Ok f)) :
    Represents w (coords ρ (denote d)) f (fun z => numeric (meaning ρ e) = some z) := by
  simp only [form,core.result.Result.Insts.CoreOpsTry.branch,Identity.pairClone] at h
  pair_return a,ha from h
  pair_return v,hv from h
  simp at h; subst f
  have m := read_ok hd vd he ρ ha
  obtain ⟨vv,ev⟩ := collect_ok (env := coords ρ (denote d)) (w := w) (rs := a.f.restrictions)
    m.wf.2.2 m.wf.2.1.1 hv
  refine ⟨m.wf.1,m.wf.2.1.1,vv,m.unit,m.nz,fun nz => (ev.mp nz).1,?_⟩
  intro z
  rw [← m.eq,fractionMeaning,present]
  simp only [ev,true_and]
  split <;> simp_all only [numeric,Option.some.injEq,reduceCtorEq] <;> tauto

def legalSide : Side → Prop
  | .Value e => validTerm e
  | .UnlessEqual s l r => legalSide s ∧ validTerm l ∧ validTerm r

def states (ρ : ℕ → ℂ) : Side → ℂ → Prop
  | .Value e, z => numeric (meaning ρ e) = some z
  | .UnlessEqual s l r, z => states ρ s z ∧ ∃ x y,
      numeric (meaning ρ l) = some x ∧ numeric (meaning ρ r) = some y ∧ x ≠ y

set_option maxHeartbeats 900000 in
theorem inspect_ok {s : Side} {f : Form} (hd : denote d ≠ 0) (vd : Canonical d)
    (hs : legalSide s) (ρ : ℕ → ℂ) (h : inspect w d s run = ok (.Ok f)) :
    Represents w (coords ρ (denote d)) f (states ρ s) := by
  let env := coords ρ (denote d)
  induction s generalizing f with
  | Value e => rw [inspect] at h; exact euler_read_spec hd vd hs ρ h
  | UnlessEqual s l r ih =>
    rw [inspect] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    pair_return x,hx from h
    pair_return a,ha from h
    pair_return b,hb from h
    claim_return diff,hf from h
    pair_return g,hg from h
    pair_return u,hu from h
    pair_return v,hv from h
    pair_return t,ht from h
    pair_return j,hj from h
    simp at h; subst f
    have cx := ih hs.1 hx
    have ca := euler_read_spec hd vd hs.2.1 ρ ha
    have cb := euler_read_spec hd vd hs.2.2 ρ hb
    have cf := Identity.crossDifference ca.top ca.bottom cb.top cb.bottom hf
    obtain ⟨vg,eg⟩ := mul_ok (env := env) ca.domain cb.domain hg
    obtain ⟨vu,eu⟩ := mul_ok (env := env) vg cf.1 hu
    obtain ⟨vv,ev⟩ := mul_ok (env := env) cx.domain vu hv
    obtain ⟨vt,et⟩ := mul_ok (env := env) ca.unit cb.unit ht
    obtain ⟨vj,ej⟩ := mul_ok (env := env) cx.unit vt hj
    have uj : evalPair w env j ≠ 0 := by rw [ej,et]; exact mul_ne_zero cx.nz (mul_ne_zero ca.nz cb.nz)
    have dom : evalPair w env v ≠ 0 ↔ evalPair w env x.domain ≠ 0 ∧
        (evalPair w env a.domain ≠ 0 ∧ evalPair w env b.domain ≠ 0) ∧ evalPair w env diff ≠ 0 := by
      rw [ev,eu,eg,mul_ne_zero_iff,mul_ne_zero_iff,mul_ne_zero_iff]
    refine ⟨cx.top,cx.bottom,vv,vj,uj,fun nz => cx.pole (dom.mp nz).1,?_⟩
    intro z
    have test := Identity.differenceNonzero ca.top ca.bottom cb.top cb.bottom hf (point w env)
    constructor
    · rintro ⟨hz,p,q,hp,hq,ne⟩
      obtain ⟨nx,ex⟩ := (cx.spec z).mp hz
      obtain ⟨na,rfl⟩ := (ca.spec p).mp hp
      obtain ⟨nb,rfl⟩ := (cb.spec q).mp hq
      exact ⟨dom.mpr ⟨nx,⟨na,nb⟩,(test (ca.pole na) (cb.pole nb)).mpr ne⟩,ex⟩
    · rintro ⟨nz,eq⟩
      obtain ⟨nx,⟨na,nb⟩,nd⟩ := dom.mp nz
      exact ⟨(cx.spec z).mpr ⟨nx,eq⟩,_,_,(ca.spec _).mpr ⟨na,rfl⟩,
        (cb.spec _).mpr ⟨nb,rfl⟩,(test (ca.pole na) (cb.pole nb)).mp nd⟩
