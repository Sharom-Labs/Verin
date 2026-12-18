module
public import Verin.Verified.Checking.Euler.Guards
import all Verin.Verified.Checking.Claim.Identity
import all Verin.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.euler verin_checking.core.identity
open verin_checking.core.gaussian
namespace Verin.Verified.Checking.Euler
open Poly (Exec)
open Returned Claim
variable {w : Usize} {run : Exec} {ρ : ℕ → ℂ} {d : Gaussian}
open Identity (Avoids WellFormed identity_sound)

private theorem nonzero (vd : Canonical d) (h : Gaussian.is_zero d = ok false) : denote d ≠ 0 := by
  intro eq
  have parts : ratValue d.real = 0 ∧ ratValue d.imaginary = 0 := by
    simpa [Complex.ext_iff,denote] using eq
  simp [Gaussian.is_zero,isZero d.real vd.1,isZero d.imaginary vd.2,parts.1,parts.2] at h

set_option maxHeartbeats 900000 in
/-- Equality of guarded partial values at every finite complex assignment.
    The input need not have real arguments or avoid tangent poles. No premise
    is made about divisibility of the chosen lattice denominator. -/
theorem euler_identity_sound {l r : Side} (vd : Canonical d) (vl : legalSide l) (vr : legalSide r)
    (h : proves w d l r run = ok (.Ok true)) (ρ : ℕ → ℂ) : ∀ z, states ρ l z ↔ states ρ r z := by
  simp only [proves,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨b,hb,h⟩ := splitBind h
  cases b
  case true => simp at h
  have hd := nonzero vd hb
  simp only [Bool.false_eq_true,ite_false] at h
  pair_return a,ha from h
  pair_return b,hb from h
  claim_return c,hc from h
  cases c
  · simp at h
  pair_return u,hu from h
  pair_return p,hp from h
  obtain ⟨x,hx,h⟩ := splitBind h
  pair_return q,hq from h
  obtain ⟨y,hy,h⟩ := splitBind h
  obtain ⟨xs,hxs,h⟩ := splitBind h
  obtain ⟨ys,hys,h⟩ := splitBind h
  claim_return t,ht from h
  cases t
  · simp at h
  obtain ⟨v,hv,h⟩ := splitBind h
  rw [checked_ok h] at hv
  let env := coords ρ (denote d)
  have left := inspect_ok hd vd vl ρ ha
  have right := inspect_ok hd vd vr ρ hb
  obtain ⟨vu,eu⟩ := mul_ok (env := env) left.unit right.unit hu
  obtain ⟨vp,ep⟩ := mul_ok (env := env) left.domain vu hp
  obtain ⟨vq,eq⟩ := mul_ok (env := env) right.domain vu hq
  have nz : evalPair w env u ≠ 0 := by rw [eu]; exact mul_ne_zero left.nz right.nz
  have ex : xs.val = [x] := by simp [verin_polynomials.core.slice.raw.from_ref] at hxs; subst xs; simp
  have ey : ys.val = [y] := by simp [verin_polynomials.core.slice.raw.from_ref] at hys; subst ys; simp
  have vx : WellFormed w.val Lex xs := by simp [WellFormed,ex,factor_ok hx,vp]
  have vy : WellFormed w.val Lex ys := by simp [WellFormed,ey,factor_ok hy,vq]
  obtain ⟨domains,values⟩ := identity_sound left.top left.bottom right.top right.bottom vx vy hc ht hv (point w env)
  have dom : evalPair w env p ≠ 0 ↔ evalPair w env q ≠ 0 := by
    simpa [Avoids,ex,ey,factor_ok hx,factor_ok hy,evalPair] using domains
  rw [ep,eq,mul_ne_zero_iff,mul_ne_zero_iff,and_iff_left nz,and_iff_left nz] at dom
  intro z
  rw [left.spec,right.spec]
  constructor
  · rintro ⟨n,e⟩
    exact ⟨dom.mp n,(values (left.pole n) (right.pole (dom.mp n))).symm.trans e⟩
  · rintro ⟨n,e⟩
    exact ⟨dom.mpr n,(values (left.pole (dom.mpr n)) (right.pole n)).trans e⟩
