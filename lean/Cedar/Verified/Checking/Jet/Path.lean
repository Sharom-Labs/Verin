module
public import Cedar.Verified.Checking.Jet.Series
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import all Cedar.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Filter Topology Asymptotics Aeneas Std Result
open cedar_checking.core.jet cedar_checking.core.gaussian
namespace Cedar.Verified.Checking.Jet
open Returned Identity Derivative
variable {α : Type} {s : Scale α} {a b c r : Sparse} {x y : Mono} {run : Poly.Exec} {k l : Usize}

variable {t : F α} {q : Filter α} {r : ℝ}

theorem log_large (ht : Tendsto t q (𝓝[≠] 0)) :
    ∀ᶠ x in q, 1 ≤ |Real.log ‖t x‖| := by
  have h := Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero.comp ht)
  filter_upwards [h.eventually (eventually_le_atBot (-1))] with x hx
  exact (le_neg.mpr hx).trans (neg_le_abs _)

theorem log_slow (ht : Tendsto t q (𝓝[≠] 0)) (hr : 0 < r) (n : ℕ) :
    Tendsto ((fun x => t x ^ (r:ℂ)) * (Complex.log ∘ t) ^ n) q (𝓝 0) := by
  have a := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (n:ℝ) (neg_lt_zero.mpr hr)).tendsto_div_nhds_zero.comp
    (tendsto_norm_nhdsNE_zero.comp ht)
  refine IsBigO.trans_tendsto (IsBigO.of_bound ((1+Real.pi)^n) ?_) a
  filter_upwards [log_large ht] with x hx
  simp only [Pi.mul_apply,Pi.pow_apply,Function.comp_apply,norm_mul,norm_pow,Complex.norm_cpow_real,
    Real.rpow_natCast,Real.rpow_neg (norm_nonneg _),div_inv_eq_mul,Real.norm_eq_abs,abs_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)]
  have le : ‖Complex.log (t x)‖ ≤ (1+Real.pi)*|Real.log ‖t x‖| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.log_re,Complex.log_im]
    nlinarith [Complex.abs_arg_le_pi (t x),Real.pi_pos]
  rw [mul_comm,← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) le n) (by positivity)

/-- All approaches to zero, including along the principal cut, and any
    positive lattice tick. Positivity of t is *not* assumed here. -/
def chart (ht : Tendsto t q (𝓝[≠] 0)) (hr : 0 < r) (a : ℂ) : Scale α where
  atPoint := q
  z := fun x => t x ^ (r:ℂ)
  L := Complex.log ∘ t
  param := a
  punctured := by
    filter_upwards [ht.eventually self_mem_nhdsWithin] with x hx
    exact Complex.cpow_ne_zero_iff.mpr (.inl hx)
  large := by
    filter_upwards [log_large ht] with x hx
    exact hx.trans (by simpa [Complex.log_re] using Complex.abs_re_le_norm (Complex.log (t x)))
  slow := log_slow ht hr

/-- The O term as printed: the power is (j+k) times the lattice tick,
    and l is the explicit power of the local logarithm. -/
theorem series_path_sound (ht : Tendsto t q (𝓝[≠] 0)) (hr : 0 < r) (a : ℂ) (j : ℤ)
    {e d : Germ} (ve : valid e) (vd : valid d)
    (h : cedar_checking.core.jet.check e d k l run = ok (.Ok true)) :
    let u := chart ht hr a
    (∀ᶠ x in q, domain u x e ∧ domain u x d) ∧
    (shifted u j e - shifted u j d) =O[q]
      (fun x => t x ^ ((r:ℂ) * ↑(j+(k.val:ℤ))) * Complex.log (t x) ^ l.val) := by
  obtain ⟨dom,ho⟩ := series_sound (chart ht hr a) j ve vd h
  exact ⟨dom,ho.congr (fun _ => rfl) (fun x => by rw [Complex.cpow_mul_int];rfl)⟩
