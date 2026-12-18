module
public import Cedar.Verified.Checking.Euler.Coordinates
import all Cedar.Verified.Checking.Gaussian
import all Cedar.Verified.Checking.Reading

@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.euler cedar_checking.core.identity
open cedar_checking.core.gaussian
namespace Cedar.Verified.Checking.Euler
open Poly (Exec)
open Returned Claim
variable {w : Usize} {run : Exec} {ρ : ℕ → ℂ} {d : Gaussian}
open cedar_arithmetic integer rational WP
variable {env : Environment} {x y z : GaussianPolynomial} {i : Usize} {D : ℂ}

theorem one_ok (h : one w = ok x) : GoodPair w x ∧ evalPair w env x = 1 := by
  simp only [one,one_mk,bind_ok] at h
  simpa [gOne_v] using constant_ok (env := env) (w := w) (g := gOne) ⟨gOne_b.1.1,gOne_b.2.1⟩ h

theorem var_ok (h : var w i = ok (.Ok x)) : GoodPair w x ∧
    evalPair w (coords ρ D) x = coordinate ρ D i.val := by
  unfold var at h
  obtain ⟨r,hr,h⟩ := splitBind h
  cases r <;> simp at h
  subst x; exact (algebra w (coords ρ D)).atom hr

theorem mul_ok (hx : GoodPair w x) (hy : GoodPair w y) (h : mul x y run = ok (.Ok z)) :
    GoodPair w z ∧ evalPair w env z = evalPair w env x * evalPair w env y := by
  unfold mul at h
  obtain ⟨r,hr,h⟩ := splitBind h
  rw [checked_ok h] at hr
  exact mulEval hx hy hr

structure Mode (w : Usize) (env : Environment) (v : Ratio) (t : ℂ) : Prop where
  vp : GoodPair w v.p
  vq : GoodPair w v.q
  np : evalPair w env v.p ≠ 0
  nq : evalPair w env v.q ≠ 0
  eq : evalPair w env v.p / evalPair w env v.q = Complex.exp t

private theorem cast_ok (n : I64) (pos : 0 ≤ n.val) :
    ((IScalar.hcast .U64 n).val : ℤ) = n.val := by
  have c := IScalar.hcast_inBounds_spec .U64 n (by scalar_tac)
  have := post c (rfl : ok (IScalar.hcast .U64 n) = _)
  omega

set_option maxHeartbeats 600000 in
theorem mode_ok {k : Rational} {v : Ratio} {t : ℂ} (axis : coordinate ρ D i.val = Complex.exp t)
    (h : mode w i k run = ok (.Ok v)) : Mode w (coords ρ D) v ((ratValue k : ℂ) * t) := by
  simp [mode,lift,Rational.impl.denominator,Rational.impl.numerator,
    core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨o,ho,h⟩ := splitBind h
  cases o <;> simp at h
  split at h
  · have ed := post (Reading.int_narrow _) ho (1#i64) rfl
    obtain ⟨m,hm,h⟩ := splitBind h
    cases m with
    | none => simp at h
    | some n =>
      have en := post (Reading.int_narrow _) hm n rfl
      have rat : (ratValue k : ℂ) = n.val := by rw [ratValue,← ed,← en]; norm_num
      rw [rat]
      simp only [] at h
      split at h
      · rename_i e; subst n
        obtain ⟨u,hu,h⟩ := splitBind h
        simp at h; subst v
        obtain ⟨vu,eu⟩ := one_ok (env := coords ρ D) hu
        exact ⟨vu,vu,by simp [eu],by simp [eu],by simp [eu]⟩
      pair_return a,ha from h
      obtain ⟨va,ea⟩ := var_ok (ρ := ρ) (D := D) ha
      rw [axis] at ea
      split at h
      · claim_return p,hp from h
        obtain ⟨u,hu,h⟩ := splitBind h
        simp at h; subst v
        obtain ⟨vu,eu⟩ := one_ok (env := coords ρ D) hu
        have vp := (Identity.positivePower va hp).2
        have eq : evalPair w (coords ρ D) p = Complex.exp (n.val * t) := by
          rw [evalPair,vp.2,map_pow,Complex.exp_int_mul,← cast_ok n (by scalar_tac),zpow_natCast]
          exact congrArg (· ^ (IScalar.hcast .U64 n).val) ea
        exact ⟨vp.1,vu,by simp [eq,Complex.exp_ne_zero],by simp [eu],by simp [eq,eu]⟩
      split at h
      · obtain ⟨u,hu,h⟩ := splitBind h
        obtain ⟨j,hj,h⟩ := splitBind h
        have neg : (-. n) ⦃ z => z.val = -n.val ⦄ := by step; assumption
        have ej := post neg hj
        claim_return q,hq from h
        simp at h; subst v
        obtain ⟨vu,eu⟩ := one_ok (env := coords ρ D) hu
        have vq := (Identity.positivePower va hq).2
        have eq : evalPair w (coords ρ D) q = Complex.exp (j.val * t) := by
          rw [evalPair,vq.2,map_pow,Complex.exp_int_mul,← cast_ok j (by scalar_tac),zpow_natCast]
          exact congrArg (· ^ (IScalar.hcast .U64 j).val) ea
        exact ⟨vu,vq.1,by simp [eu],by simp [eq,Complex.exp_ne_zero],by simp [eu,eq,ej,Complex.exp_neg]⟩
      · simp at h
  · simp at h
