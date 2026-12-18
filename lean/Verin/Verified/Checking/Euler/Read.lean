module
public import Verin.Verified.Checking.Euler.WaveRead
import all Verin.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.euler verin_checking.core.identity
open verin_checking.core.gaussian
namespace Verin.Verified.Checking.Euler
open Poly (Exec)
open Returned Claim
variable {w : Usize} {run : Exec} {ρ : ℕ → ℂ} {d : Gaussian}

def validTerm : Term → Prop
  | .Constant g => Canonical g
  | .Symbol _ => True
  | .Wave _ x => legal x
  | .Add l r | .Multiply l r => validTerm l ∧ validTerm r
  | .Power e _ => validTerm e

def meaning (ρ : ℕ → ℂ) : Term → Meaning
  | .Constant g => .number (denote g)
  | .Symbol i => .number (basis ρ i.val)
  | .Wave k x => waveValue (affine ρ x) k
  | .Add l r => combine .Add (meaning ρ l) (meaning ρ r)
  | .Multiply l r => combine .Multiply (meaning ρ l) (meaning ρ r)
  | .Power e k => combine (.Power none) (meaning ρ e) (.number (k.val : ℂ))

private theorem finish_ok {f : Option (verin_checking.core.reading.Fraction GaussianPolynomial)}
    {u : GaussianPolynomial} {out : Output} (h : finish f u = ok (.Ok out)) :
    f = some out.f ∧ out.unit = u := by
  cases f <;> simp [finish] at h
  subst out; exact ⟨rfl,rfl⟩

set_option maxHeartbeats 900000 in
theorem read_ok {e : Term} {out : Output} (hd : denote d ≠ 0) (vd : Canonical d)
    (he : validTerm e) (ρ : ℕ → ℂ) (h : read w d e run = ok (.Ok out)) :
    Reads w (coords ρ (denote d)) out (meaning ρ e) := by
  let env := coords ρ (denote d)
  induction e generalizing out with
  | Constant g =>
    rw [verin_checking.core.euler.read] at h
    simp only [Gaussian.Insts.CoreCloneClone.clone,ratClone,bind_ok] at h
    obtain ⟨a,ha,h⟩ := splitBind h
    obtain ⟨u,hu,h⟩ := splitBind h
    obtain ⟨va,ea⟩ := constant_ok (w := w) (env := env) (g := g) he ha
    obtain ⟨vu,eu⟩ := one_ok (env := env) hu
    exact fraction_ok va vu vu (by rw [eu];simp) h (by rw [ea,eu]; simp [meaning,Reading.present])
  | Symbol i =>
    rw [verin_checking.core.euler.read] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    obtain ⟨j,hj,h⟩ := splitBind h
    pair_return a,ha from h
    obtain ⟨u,hu,h⟩ := splitBind h
    obtain ⟨va,ea⟩ := var_ok (ρ := ρ) (D := denote d) ha
    obtain ⟨vu,eu⟩ := one_ok (env := env) hu
    rw [triple hj,raw] at ea
    exact fraction_ok va vu vu (by rw [eu];simp) h (by simp [ea,eu,env,meaning,Reading.present])
  | Wave k x => rw [verin_checking.core.euler.read] at h; exact wave_ok hd vd he ρ h
  | Power e k ih =>
    rw [verin_checking.core.euler.read] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    pair_return a,ha from h
    pair_return f,hf from h
    obtain ⟨ef,eu⟩ := finish_ok h
    rw [ef] at hf
    have m := ih he ha
    obtain ⟨wf,eq⟩ := Reading.raised_ok (algebra w (coords ρ (denote d))) m.wf none True k run hf
    exact ⟨wf,eu.symm ▸ m.unit,by rw [eu];exact m.nz,by rw [eq,m.eq,meaning]⟩
  | Add l r il ir | Multiply l r il ir =>
    rw [verin_checking.core.euler.read] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    pair_return a,ha from h
    pair_return b,hb from h
    pair_return f,hf from h
    pair_return u,hu from h
    obtain ⟨ef,eu⟩ := finish_ok h
    rw [ef] at hf
    have ma := il he.1 ha
    have mb := ir he.2 hb
    obtain ⟨vu,ev⟩ := mul_ok (env := env) ma.unit mb.unit hu
    first
    | guard_hyp hf : verin_checking.core.reading.sum ops w a.f b.f run = ok (.Ok (some out.f))
      obtain ⟨wf,eq⟩ := Reading.sum_ok (algebra w (coords ρ (denote d))) ma.wf mb.wf True True run hf
    | obtain ⟨wf,eq⟩ := Reading.product_ok (algebra w (coords ρ (denote d))) ma.wf mb.wf True True run hf
    refine ⟨wf,by rw [eu];exact vu,by rw [eu,ev];exact mul_ne_zero ma.nz mb.nz,?_⟩
    simpa only [and_self,ma.eq,mb.eq,meaning] using eq
