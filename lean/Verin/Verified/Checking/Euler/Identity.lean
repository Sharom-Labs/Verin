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

private theorem inclusion_sound {target source after : Obstruction} {env : Environment}
    (vt : GoodPair w target.polynomial) (vs : GoodPair w source.polynomial)
    (h : domain_inclusion target source run = ok (.Ok true, after)) :
    after.polynomial = target.polynomial ∧
      (evalPair w env source.polynomial ≠ 0 → evalPair w env target.polynomial ≠ 0) := by
  simp only [domain_inclusion,verin_polynomials.core.slice.raw.from_ref,bind_ok] at h
  obtain ⟨⟨result,exponent⟩,hr,h⟩ := splitBind h
  simp at h
  obtain ⟨rfl,rfl⟩ := h
  refine ⟨rfl,fun sourceNZ => ?_⟩
  unfold domain_inclusion_loop at hr
  let singleton := fun x : Obstruction => Aeneas.Std.Slice.from [x] (by scalar_tac)
  let φ := point w env
  have vsingle : WellFormed w.val Lex (singleton source) := by simp [WellFormed,singleton,vs]
  have safe : Avoids φ (singleton source) := by simpa [Avoids,singleton,φ,evalPair] using sourceNZ
  refine loopOk (domain_inclusion_loop.body target.polynomial run target.exponent (singleton source))
    (fun _ r => r.1 = .Ok true → evalPair w env target.polynomial ≠ 0)
    ?_ ?_ _ _ hr rfl
  · rintro i ⟨r,j⟩ body yes
    simp only at yes
    subst r
    simp only [domain_inclusion_loop.body,verin_polynomials.core.slice.raw.from_ref,bind_ok] at body
    obtain ⟨witness,hw,body⟩ := splitBind body
    obtain ⟨answer,ha,body⟩ := splitBind body
    have accepted : answer = .Ok true := by
      split at body
      · simp_all
      · cases answer with
        | Ok b => simp_all
        | Err e =>
          cases e <;> simp at body
          split at body
          · obtain ⟨_,_,body⟩ := splitBind body
            obtain ⟨_,_,body⟩ := splitBind body
            simp at body
          · simp at body
    have proof := checked_ok (accepted ▸ ha)
    rw [proof] at hw
    have valid : WellFormed w.val Lex (singleton ⟨target.polynomial,i⟩) := by
      simp [WellFormed,singleton,vt]
    have result := Identity.vanishTogether valid vsingle hw safe
    simpa [Avoids,singleton,φ,evalPair] using result
  · intro _ _ _ _ ih
    exact ih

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
  obtain ⟨⟨first,x'⟩,hxy,h⟩ := splitBind h
  cases first with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok accepted =>
    cases accepted
    · simp at h
    obtain ⟨cf,hcf,h⟩ := splitBind h
    have eq : cf = core.ops.control_flow.ControlFlow.Continue true := by
      exact (Result.ok_injective hcf).symm
    subst cf
    change (if true = true then (do let (r, _) ← domain_inclusion y x' run; ok r)
      else ok (.Ok false)) = ok (.Ok true) at h
    rw [ite_eq_left rfl] at h
    obtain ⟨⟨second,y'⟩,hyx,h⟩ := splitBind h
    change ok second = ok (.Ok true) at h
    have eq := Result.ok_injective h
    subst second
    let env := coords ρ (denote d)
    have left := inspect_ok hd vd vl ρ ha
    have right := inspect_ok hd vd vr ρ hb
    obtain ⟨vu,eu⟩ := mul_ok (env := env) left.unit right.unit hu
    obtain ⟨vp,ep⟩ := mul_ok (env := env) left.domain vu hp
    obtain ⟨vq,eq⟩ := mul_ok (env := env) right.domain vu hq
    have nz : evalPair w env u ≠ 0 := by rw [eu]; exact mul_ne_zero left.nz right.nz
    have vx : GoodPair w x.polynomial := by simpa [factor_ok hx] using vp
    have vy : GoodPair w y.polynomial := by simpa [factor_ok hy] using vq
    have ⟨unchanged,lr⟩ := inclusion_sound (env := env) vx vy hxy
    have vx' : GoodPair w x'.polynomial := by rw [unchanged]; exact vx
    have ⟨_,rl⟩ := inclusion_sound (env := env) vy vx' hyx
    have dom : evalPair w env p ≠ 0 ↔ evalPair w env q ≠ 0 := by
      rw [factor_ok hx,factor_ok hy] at lr
      rw [unchanged,factor_ok hx,factor_ok hy] at rl
      exact ⟨rl,lr⟩
    have cross := Identity.crossProducts left.top left.bottom right.top right.bottom hc
    have values (l : evalPair w env a.bottom ≠ 0) (r : evalPair w env b.bottom ≠ 0) :
        evalPair w env a.top / evalPair w env a.bottom =
          evalPair w env b.top / evalPair w env b.bottom := by
      rw [div_eq_div_iff l r]
      simpa [evalPair,map_mul] using congrArg (point w env) cross.2.2
    rw [ep,eq,mul_ne_zero_iff,mul_ne_zero_iff,and_iff_left nz,and_iff_left nz] at dom
    intro z
    rw [left.spec,right.spec]
    constructor
    · rintro ⟨n,e⟩
      exact ⟨dom.mp n,(values (left.pole n) (right.pole (dom.mp n))).symm.trans e⟩
    · rintro ⟨n,e⟩
      exact ⟨dom.mpr n,(values (left.pole (dom.mpr n)) (right.pole n)).trans e⟩
