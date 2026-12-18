module
public import Verin.Verified.Checking.Derivative.Slope
public import Verin.Verified.Checking.Derivative.Calculus
import all Verin.Verified.Checking.Gaussian
import all Verin.Verified.Checking.Euler.Identity
import all Verin.Verified.Checking.Claim.Identity

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.derivative
open verin_checking.core.euler (Term Linear Side)
open verin_checking.core.gaussian
namespace Verin.Verified.Checking.Derivative
open Euler Returned
variable {ρ : ℕ → ℂ} {e : Input} {x : Linear} {t : Term}
open Claim Filter Topology
variable {w : Usize} {run : Poly.Exec} {d : Gaussian} {n : Needs}
  {args : ℕ → ℂ} {answer : Side}

/-- A successful first derivative check gives a *defined* candidate with
    the right value at every source point, including at zeros of positive
    powers. Off-cut obligations are those actually returned by `check`. -/
theorem derivative_sound (vd : Canonical d) (v : valid ρ args e) (va : legalSide answer)
    (h : verin_checking.core.derivative.check w d e answer run = ok (.Ok (some n)))
    (hs : discharged args n) (hd : domain ρ e) :
    (∀ᶠ z in 𝓝 (ρ 1), domain (vary ρ z) e) ∧
    ∃ y, states ρ answer y ∧ HasDerivAt (fun z => eval (vary ρ z) e) y (ρ 1) := by
  simp only [verin_checking.core.derivative.check,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨t,ht,h⟩ := splitBind h
  simp only [pow,zero_mk,bind_ok] at h
  pair_return b,hb from h
  cases b
  · simp at h
  obtain ⟨k,hk,h⟩ := splitBind h
  simp at h; subst k
  have cut := needs_ok v hk hs
  have r := slope_ok v hd ht
  have vr : legalSide (.UnlessEqual answer (.Power t 0#i64) (.Constant gZero)) :=
    ⟨va,r.valid,gZero_b.1.1,gZero_b.2.1⟩
  have equality := euler_identity_sound vd (l := .Value t) r.valid vr hb ρ (tangent ρ e)
  exact ⟨locally_defined hd cut,_,(equality.mp (by simp [states,r.eq,numeric])).1,analytic hd cut⟩

/-- Value part of the Stage 3 comparison with both pole hypotheses
    supplied by the two readings, not by matching domains. -/
private theorem agreement {y z : ℂ} (vd : Canonical d) (r : Rep ρ t z)
    (va : legalSide answer) (hy : states ρ answer y)
    (h : verin_checking.core.euler.agrees w d t answer run = ok (.Ok true)) : z = y := by
  simp only [verin_checking.core.euler.agrees,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨b,hb,h⟩ := splitBind h
  cases b
  case true => simp at h
  have hd := Euler.nonzero vd hb
  simp only [Bool.false_eq_true,ite_false] at h
  pair_return a,ha from h
  pair_return b,hb from h
  obtain ⟨c,hc,h⟩ := splitBind h
  rw [checked_ok h] at hc
  have l := euler_read_spec hd vd r.valid ρ ha
  have u := inspect_ok hd vd va ρ hb
  obtain ⟨na,ea⟩ := (l.spec z).mp (by simp [r.eq,numeric])
  obtain ⟨nb,eb⟩ := (u.spec y).mp hy
  -- Specialize identity_sound to the intersection: no *additional*
  -- restrictions remain after extracting na and nb from the two specs.
  let empty : Identity.Guards := ⟨0,.nil,by simp⟩
  have e0 : empty.val = [] := rfl
  have wf : Identity.WellFormed w.val Lex empty := by simp [Identity.WellFormed,e0]
  have vac : verin_checking.core.identity.vanish_together empty empty run = ok (.Ok true) := by
    simp [verin_checking.core.identity.vanish_together,core.slice.Slice.is_empty,Slice.length,e0]
  have eq := Identity.identity_sound l.top l.bottom u.top u.bottom wf wf hc vac vac
    (point w (coords ρ (denote d)))
  exact ea.symm.trans ((eq.2 (l.pole na) (u.pole nb)).trans eb)

/-- Primitive and integrand may have different poles. No assumption
    about an engine derivative, or about differentiability of the answer. -/
theorem antiderivative_sound {primitive : Input} {integrand : Side} {y : ℂ}
    (vd : Canonical d) (v : valid ρ args primitive) (va : legalSide integrand)
    (h : verin_checking.core.derivative.primitive w d primitive integrand run = ok (.Ok (some n)))
    (hs : discharged args n) (hd : domain ρ primitive) (hy : states ρ integrand y) :
    (∀ᶠ z in 𝓝 (ρ 1), domain (vary ρ z) primitive) ∧
    HasDerivAt (fun z => eval (vary ρ z) primitive) y (ρ 1) := by
  simp only [verin_checking.core.derivative.primitive,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨t,ht,h⟩ := splitBind h
  pair_return b,hb from h
  cases b
  · simp at h
  obtain ⟨k,hk,h⟩ := splitBind h
  simp at h; subst k
  have cut := needs_ok v hk hs
  rw [← agreement vd (slope_ok v hd ht) va hy hb]
  exact ⟨locally_defined hd cut,analytic hd cut⟩
