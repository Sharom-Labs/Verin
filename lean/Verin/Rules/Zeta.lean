module
public import Verin.HurwitzBranch
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.Injectivity
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

@[expose] public section
namespace Verin.Rules
open Verin.HurwitzBranch

/- Exact values and the analytic continuation that validates the left-tail
   enclosure. The guards exclude mathlib's totalized pole value. -/
theorem zetaTrivialZero (n : ℕ) : riemannZeta (-2 * (n + 1)) = 0 :=
  riemannZeta_neg_two_mul_nat_add_one n

theorem zetaSlopeAtZero : deriv riemannZeta 0 = -Complex.log (2 * Real.pi) / 2 :=
  deriv_riemannZeta_zero

theorem zetaNonpositiveInteger (n : ℕ) :
    riemannZeta (-n) = -bernoulli' (n + 1) / (n + 1) := riemannZeta_neg_nat_eq_bernoulli' n

theorem zetaPositiveEven (n : ℕ) (hn : n ≠ 0) :
    riemannZeta (2 * n) = (-1) ^ (n + 1) * (2 : ℂ) ^ (2 * n - 1) *
      (Real.pi : ℂ) ^ (2 * n) * bernoulli (2 * n) / (Nat.factorial (2 * n) : ℂ) :=
  riemannZeta_two_mul_nat hn

theorem zetaLeftReflection {s : ℂ} (hs : s.re < 0) :
    riemannZeta s = 2 * (2 * Real.pi : ℂ) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
      Complex.cos (Real.pi * (1 - s) / 2) * riemannZeta (1 - s) := by
  have hn (n : ℕ) : 1 - s ≠ -(n : ℂ) := by
    intro h
    have h' := congrArg Complex.re h
    norm_num [Complex.sub_re, Complex.neg_re] at h'
    have hp : 0 ≤ (n : ℝ) := by positivity
    linarith
  have h1 : 1 - s ≠ 1 := by
    intro h
    have h' := congrArg Complex.re h
    norm_num [Complex.sub_re] at h'
    linarith
  simpa using riemannZeta_one_sub hn h1

open Filter Asymptotics Set in
open scoped Topology in
theorem zetaLaurentConstantAtOne :
    (fun s : ℂ => riemannZeta s - 1/(s-1) + Complex.digamma 1)
      =O[𝓝[≠] 1] (fun s => s - 1) := by
  let f (s : ℂ) := riemannZeta s - 1/(s-1)
  have hlim : Tendsto f (𝓝[≠] 1) (𝓝 (-Complex.digamma 1)) := by
    simpa [f, Complex.digamma_one] using tendsto_riemannZeta_sub_one_div
  have hd : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) := by
    intro s hs
    have hne : s ≠ 1 := by simpa using hs
    have hsub : DifferentiableAt ℂ (fun x : ℂ => x - 1) s := by fun_prop
    exact ((differentiableAt_riemannZeta hne).sub
      ((differentiableAt_const (1 : ℂ)).div hsub (sub_ne_zero.mpr hne))).differentiableWithinAt
  have hbd : IsBoundedUnder (· ≤ ·) (𝓝[≠] 1) (fun s => ‖f s - f 1‖) := by
    have h := (hlim.sub (tendsto_const_nhds (x := f 1))).norm
    exact ⟨_, eventually_map.mpr (h.eventually_le_const (lt_add_one _))⟩
  have hu := Complex.differentiableOn_update_limUnder_insert_of_isLittleO
    self_mem_nhdsWithin hd (IsBoundedUnder.isLittleO_sub_self_inv hbd)
  have hins : insert (1 : ℂ) {1}ᶜ = univ := by ext x; simp; exact em (x = 1)
  rw [hins, differentiableOn_univ, hlim.limUnder_eq] at hu
  refine ((hu 1).isBigO_sub).mono nhdsWithin_le_nhds |>.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hne : s ≠ 1 := by simpa using hs
  simp [Function.update_of_ne hne, f]

open Filter in
open scoped Topology in
theorem zetaAtTop : Tendsto (fun x : ℝ => riemannZeta (x : ℂ)) atTop (𝓝 1) := by
  have ha : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < ⊤ := by
    rw [LSeries.abscissaOfAbsConv_one]
    exact EReal.coe_lt_top 1
  refine (LSeries.tendsto_atTop ha).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact LSeries_one_eq_riemannZeta (by simpa using hx)

theorem hurwitzZetaZeroOrder (a : ℂ) : hurwitz 0 a = 1 / 2 - a := by
  rw [hurwitz, show hurwitzDepth 0 = 2 by norm_num [hurwitzDepth]]
  simp [hurwitzStep]

variable {f : ℂ → ℂ} {z df s : ℂ}

theorem derivativeRiemannZeta (h : HasDerivAt f df z) (hs : f z ≠ 1) :
    HasDerivAt (fun t => riemannZeta (f t)) (deriv riemannZeta (f z) * df) z :=
  (differentiableAt_riemannZeta hs).hasDerivAt.comp z h

theorem derivativeHurwitzZetaInShift (h : HasDerivAt f df z) (h0 : s ≠ 0) (h1 : s ≠ 1)
    (ha : 0 < (f z).re) :
    HasDerivAt (fun t => hurwitz s (f t)) ((-s * hurwitz (s + 1) (f z)) * df) z :=
  (hasDerivAt_hurwitz h0 h1 ha).comp z h

theorem derivativeHurwitzZetaAtZeroOrder (h : HasDerivAt f df z) (_ha : 0 < (f z).re) :
    HasDerivAt (fun t => hurwitz 0 (f t)) (-df) z := by
  simpa only [hurwitzZetaZeroOrder] using h.const_sub (1 / 2)

end Verin.Rules
