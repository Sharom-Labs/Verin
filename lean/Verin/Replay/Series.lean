module
public import Verin.Rules.SeriesValuation
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! Small proof terms for checking vanishing jets. Each differentiation
step is valid on a neighbourhood, not just at zero. -/
public section
open Verin.Rules
open Complex Filter Topology Asymptotics
namespace Verin.Replay.Series
variable {f g u v : ℂ → ℂ}
@[expose] def D (f g : ℂ → ℂ) := ∀ᶠ x in 𝓝 0, HasDerivAt f (g x) x
lemma did : D (fun t => t) (fun _ => 1) := Eventually.of_forall (fun x => hasDerivAt_id' x)
lemma dc (a : ℂ) : D (fun _ => a) (fun _ => 0) := Eventually.of_forall (fun x => hasDerivAt_const x a)
lemma da (h : D f u) (k : D g v) : D (fun t => f t + g t) (fun t => u t + v t) := by
  filter_upwards [h,k] with t ht kt using ht.fun_add kt
lemma dm (h : D f u) (k : D g v) : D (fun t => f t * g t) (fun t => u t * g t + f t * v t) := by
  filter_upwards [h,k] with t ht kt using ht.fun_mul kt
lemma dp (n : ℕ) (h : D f u) : D (fun t => f t ^ n) (fun t => n * f t ^ (n-1) * u t) := by
  filter_upwards [h] with t ht using ht.fun_pow n
lemma de (h : D f u) : D (fun t => exp (f t)) (fun t => exp (f t) * u t) := by
  filter_upwards [h] with t ht using ht.cexp

lemma base : SeriesZeros f 0 := by intro k hk; omega
lemma step {n : ℕ} (hz : f 0 = 0) (h : D f g) (tail : SeriesZeros g n) : SeriesZeros f (n+1) := by
  rintro (_|k) hk
  · simpa
  · have e : deriv f =ᶠ[𝓝 0] g := h.mono fun t ht => ht.deriv
    rw [iteratedDeriv_succ', e.iteratedDeriv_eq]
    exact tail k (by omega)
lemma analytic (h : D f u) : AnalyticAt ℂ f 0 :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr (h.mono fun _ e => e.differentiableAt)
lemma ds (h : D f u) (k : D g v) : D (fun t => f t - g t) (fun t => u t - v t) := by
  filter_upwards [h,k] with t ht kt using ht.fun_sub kt
lemma dn (h : D f u) : D (fun t => -f t) (fun t => -u t) := by
  filter_upwards [h] with t ht using ht.neg
lemma sine (h : D f u) : D (fun t => sin (f t)) (fun t => cos (f t) * u t) := by
  filter_upwards [h] with t ht using ht.csin
lemma cosine (h : D f u) : D (fun t => cos (f t)) (fun t => -sin (f t) * u t) := by
  filter_upwards [h] with t ht using ht.ccos
lemma logarithm (h : D f u) (cut : f 0 ∈ slitPlane) :
    D (fun t => log (f t)) (fun t => u t / f t) := by
  filter_upwards [h,(analytic h).continuousAt.eventually (isOpen_slitPlane.mem_nhds cut)] with t ht kt using ht.clog kt
lemma fractional (p : ℂ) (h : D f u) (cut : f 0 ∈ slitPlane) :
    D (fun t => f t ^ p) (fun t => p * f t ^ (p-1) * u t) := by
  filter_upwards [h,(analytic h).continuousAt.eventually (isOpen_slitPlane.mem_nhds cut)] with t ht kt using ht.cpow_const kt
lemma quotient (h : D f u) (k : D g v) (nz : g 0 ≠ 0) :
    D (fun t => f t / g t) (fun t => (u t * g t - f t * v t) / g t ^ 2) := by
  filter_upwards [h,k,(analytic k).continuousAt.eventually_ne nz] with t ht kt e using ht.fun_div kt e
lemma inverse (h : D f u) (nz : f 0 ≠ 0) :
    D (fun t => (f t)⁻¹) (fun t => -u t / f t ^ 2) := by
  filter_upwards [h,(analytic h).continuousAt.eventually_ne nz] with t ht e using ht.fun_inv e

macro "verin_derivative" : tactic => `(tactic|
  (repeat' first
    | with_reducible apply dc
    | with_reducible apply did
    | with_reducible apply da
    | with_reducible apply ds
    | with_reducible apply dn
    | with_reducible apply dp
    | with_reducible apply dm
    | with_reducible apply de
    | with_reducible apply sine
    | with_reducible apply cosine
    | with_reducible apply logarithm
    | with_reducible apply fractional
    | with_reducible apply quotient
    | with_reducible apply inverse) <;> norm_num)
macro "verin_zeros" : tactic => `(tactic|
  (repeat' (
    apply step
    · norm_num <;> ring1
    · verin_derivative
    try simp only [mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,sub_zero,
      zero_sub,pow_zero,pow_one,Nat.reduceSub])
   exact base))

lemma unit {a : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (nz : a 0 ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), a z ≠ 0 :=
  (ha.continuousAt.eventually_ne nz).filter_mono nhdsWithin_le_nhds
