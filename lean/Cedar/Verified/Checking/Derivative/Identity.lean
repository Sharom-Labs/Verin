module
public import Cedar.Verified.Checking.Derivative.Slope
public import Cedar.Verified.Checking.Derivative.Calculus
import all Cedar.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.derivative
open cedar_checking.core.euler (Term Linear Side)
open cedar_checking.core.gaussian
namespace Cedar.Verified.Checking.Derivative
open Euler Returned
variable {ρ : ℕ → ℂ} {e : Input} {x : Linear} {t : Term}
open Claim Filter Topology
variable {w : Usize} {run : Poly.Exec} {d : Gaussian} {n : Needs}
  {args : ℕ → ℂ} {answer : Side}

/-- A successful first derivative check gives a *defined* candidate with
    the right value at every source point, including at zeros of positive
    powers. Off-cut obligations are those actually returned by `check`. -/
theorem derivative_sound (vd : Canonical d) (v : valid ρ args e) (va : legalSide answer)
    (h : cedar_checking.core.derivative.check w d e answer run = ok (.Ok (some n)))
    (hs : discharged args n) (hd : domain ρ e) :
    (∀ᶠ z in 𝓝 (ρ 1), domain (vary ρ z) e) ∧
    ∃ y, states ρ answer y ∧ HasDerivAt (fun z => eval (vary ρ z) e) y (ρ 1) := by
  simp only [cedar_checking.core.derivative.check,core.result.Result.Insts.CoreOpsTry.branch] at h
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

/-- In the other direction, the checked primitive differentiates to any
    value of the integrand. No assumption about an engine derivative. -/
theorem antiderivative_sound {primitive : Input} {integrand : Side} {y : ℂ}
    (vd : Canonical d) (v : valid ρ args primitive) (va : legalSide integrand)
    (h : cedar_checking.core.derivative.check w d primitive integrand run = ok (.Ok (some n)))
    (hs : discharged args n) (hd : domain ρ primitive) (hy : states ρ integrand y) :
    HasDerivAt (fun z => eval (vary ρ z) primitive) y (ρ 1) := by
  obtain ⟨_,z,hz,dz⟩ := derivative_sound vd v va h hs hd
  suffices z = y by rwa [← this]
  clear va h
  induction integrand with
  | Value e => exact Option.some.inj (hz.symm.trans hy)
  | UnlessEqual s l r ih => exact ih hy.1 hz.1
