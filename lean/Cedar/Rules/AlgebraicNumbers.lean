module
public import Cedar.Rules.Winding
public import Mathlib.FieldTheory.Minpoly.Basic

public section
namespace Cedar.Rules
open Polynomial
open scoped ComplexConjugate

/-- Pair sums use distinct roots. For real coefficients conjugation supplies
that other root, and the doubled projection is therefore among the sums. -/
theorem conjugatePairSum {p s : ℂ[X]} {z : ℂ} (root : p.IsRoot z) (nonreal : z.im ≠ 0)
    (closed : ∀ w, p.IsRoot w → p.IsRoot (conj w))
    (sums : ∀ u v, p.IsRoot u → p.IsRoot v → u ≠ v → s.IsRoot (u+v)) :
    s.IsRoot ((2*z.re : ℝ) : ℂ) := by
  rw [← Complex.add_conj]
  exact sums _ _ root (closed _ root) (fun e => nonreal (Complex.conj_eq_iff_im.mp e.symm))

/-- The product of both pair-sum polynomials has one distinct real root
in the doubled hull. Thus the secondary comparison is decisive. -/
theorem equalRealPartOrder {s t : ℂ[X]} {z w : ℂ} {l r : ℝ}
    (left : s.IsRoot ((2*z.re : ℝ) : ℂ)) (right : t.IsRoot ((2*w.re : ℝ) : ℂ))
    (a : 2*z.re ∈ Set.Ioo l r) (b : 2*w.re ∈ Set.Ioo l r)
    (one : ∃! x : ℝ, x ∈ Set.Ioo l r ∧ (s*t).IsRoot (x : ℂ))
    (separated : ∃ h, |z.im| < h ∧ h ≤ |w.im|) : z.re = w.re ∧ |z.im| < |w.im| := by
  obtain ⟨_,u,v⟩ := separated
  unfold IsRoot at left right
  have e := one.unique ⟨a,by rw [IsRoot.def,eval_mul,left,zero_mul]⟩ ⟨b,by rw [IsRoot.def,eval_mul,right,mul_zero]⟩
  exact ⟨by linarith,u.trans_le v⟩
end Cedar.Rules
