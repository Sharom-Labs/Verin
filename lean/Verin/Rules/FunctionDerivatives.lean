module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Verin.Rules.Derivatives

/-! A position `i : Fin n` denotes Verin argument `i.val + 1`. Lists of
positions run from the innermost derivative head to the outermost. -/
@[expose] public section
namespace Verin.Rules
open Filter Topology
variable {n : ℕ} {L : Type*} [NontriviallyNormedField L]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace L E]

noncomputable def derivativeOf (f : (Fin n → L) → E) (i : Fin n) (z : (Fin n → L)) : E :=
  fderiv L f z (Pi.single i 1)

/-- It really is the derivative obtained by varying just argument i. -/
theorem derivativeCoordinate {f : (Fin n → L) → E} {z : Fin n → L}
    (h : DifferentiableAt L f z) (i : Fin n) :
    HasDerivAt (fun t : L => f (z + t • Pi.single i 1)) (derivativeOf f i z) 0 := by
  have d := ((hasDerivAt_id' (0:L)).smul_const (Pi.single i (1:L))).const_add z
  simpa only [one_smul,Function.comp_def,derivativeOf] using
    h.hasFDerivAt.comp_hasDerivAt_of_eq 0 d (by simp)

/-- Module-valued form, in particular for a complex-valued function of
real arguments. The partials are taken over the argument field L. -/
theorem derivativeApplicationSmul {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K L]
    [NormedSpace K E] [IsScalarTower K L E]
    {f : (Fin n → L) → E} {u : K → Fin n → L} {du : Fin n → L} {x : K}
    (hf : DifferentiableAt L f (u x)) (hu : ∀ i, HasDerivAt (fun t => u t i) (du i) x) :
    HasDerivAt (fun t => f (u t)) (∑ i, du i • derivativeOf f i (u x)) x := by
  apply ((hf.hasFDerivAt.restrictScalars K).comp_hasDerivAt x
    (show HasDerivAt u du x from (hasDerivAt_pi (φ := u) (φ' := du)).mpr hu)).congr_deriv
  change fderiv L f (u x) du = _
  conv => lhs; arg 2; rw [← Finset.univ_sum_single du]
  rw [map_sum]; apply Finset.sum_congr rfl; intro i _
  rw [show Pi.single i (du i) = du i • Pi.single i (1:L) by rw [← Pi.single_smul',smul_eq_mul,mul_one],
    map_smul]; rfl

/-- Includes complex argument tuples depending on a real parameter. -/
theorem derivativeApplication {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K L]
    {f : (Fin n → L) → L} {u : K → Fin n → L} {du : Fin n → L} {x : K}
    (hf : DifferentiableAt L f (u x)) (hu : ∀ i, HasDerivAt (fun t => u t i) (du i) x) :
    HasDerivAt (fun t => f (u t)) (∑ i, derivativeOf f i (u x) * du i) x := by
  apply (derivativeApplicationSmul hf hu).congr_deriv
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

noncomputable def partials (f : (Fin n → L) → E) : List (Fin n) → (Fin n → L) → E
  | [] => f
  | i :: rest => partials (derivativeOf f i) rest

variable {f g : (Fin n → L) → E} {z : (Fin n → L)}

private lemma partialSmooth {k : ℕ} (h : ContDiffAt L (↑k+1) f z) (i : Fin n) :
    ContDiffAt L k (derivativeOf f i) z :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const

/-- Applying further derivatives to a swap needs local equality, not
just equality of values at the point. -/
private lemma partialsCongr (h : f =ᶠ[𝓝 z] g) (l : List (Fin n)) : partials f l z = partials g l z := by
  induction l generalizing f g with
  | nil => exact h.eq_of_nhds
  | cons i l ih =>
    apply ih (f := derivativeOf f i) (g := derivativeOf g i)
    filter_upwards [h.eventuallyEq_nhds] with y hy
    unfold derivativeOf; rw [hy.fderiv_eq]

variable [IsRCLikeNormedField L]

theorem derivativeMixed (h : ContDiffAt L 2 f z) (i j : Fin n) :
    derivativeOf (derivativeOf f i) j z = derivativeOf (derivativeOf f j) i z := by
  have d := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have e (a b : Fin n) : derivativeOf (derivativeOf f a) b z =
      fderiv L (fderiv L f) z (Pi.single b 1) (Pi.single a 1) := by
    unfold derivativeOf
    rw [fderiv_clm_apply d (differentiableAt_const _)]
    simp
  rw [e,e]
  exact h.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) _ _

/-- Any sorting of nested heads, including repeated positions. -/
theorem derivativePartialsPerm {l r : List (Fin n)} (p : l.Perm r)
    (h : ContDiffAt L l.length f z) : partials f l z = partials f r z := by
  induction p generalizing f with
  | nil => rfl
  | cons i _ ih =>
    rw [List.length_cons,Nat.cast_succ] at h
    exact ih (partialSmooth h i)
  | swap i j l =>
    apply partialsCongr (f := derivativeOf (derivativeOf f j) i)
      (g := derivativeOf (derivativeOf f i) j) _ l
    have h2 : ContDiffAt L 2 f z := h.of_le (by exact_mod_cast (show 2 ≤ (j::i::l).length by simp))
    filter_upwards [h2.eventually (by norm_num)] with y hy using derivativeMixed hy j i
  | trans p _ ih jk => exact (ih h).trans (jk (p.length_eq ▸ h))
end Verin.Rules
