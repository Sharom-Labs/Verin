module
public import Mathlib.Algebra.Polynomial.Sturm.Sequence
public import Mathlib.Data.List.SignVariations
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
@[expose] public section
namespace Verin.Theory.Sturm
open Polynomial Filter Topology SignType

noncomputable def variations (p q : ℝ[X]) (x : ℝ) : ℕ :=
  ((sturmSeq p q).map (eval x)).signVariations

lemma stable {p : ℝ[X]} {x : ℝ} (h : p.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x, sign (p.eval y) = sign (p.eval x) ∧ p.eval y ≠ 0 := by
  rcases h.lt_or_gt with l|l
  · filter_upwards [p.continuous.continuousAt.eventually_lt continuousAt_const l] with y hy
    exact ⟨(sign_neg hy).trans (sign_neg l).symm,hy.ne⟩
  filter_upwards [continuousAt_const.eventually_lt p.continuous.continuousAt l] with y hy
  exact ⟨(sign_pos hy).trans (sign_pos l).symm,hy.ne'⟩

/-- A zero between opposite signs can be replaced by *any* value. -/
lemma bridge {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (opp : sign a ≠ sign c)
    (b : ℝ) (l : List ℝ) :
    (a :: b :: c :: l).signVariations = (c :: l).signVariations + 1 := by
  by_cases z : b = 0
  · rw [z,List.signVariations_cons_zero_cons,List.signVariations_cons_cons_of_ne_zero l ha hc,
      ite_eq_right opp]
  rw [List.signVariations_cons_cons_of_ne_zero _ ha z,List.signVariations_cons_cons_of_ne_zero _ z hc]
  have sa := sign_ne_zero.mpr ha; have sb := sign_ne_zero.mpr z; have sc := sign_ne_zero.mpr hc
  revert opp sa sb sc
  cases sign a <;> cases sign b <;> cases sign c <;> simp

lemma two {p q : ℝ[X]} {x : ℝ} (a : p.eval x ≠ 0) (b : q.eval x ≠ 0) :
    variations p q x = variations q (-p % q) x +
      (if sign (p.eval x) = sign (q.eval x) then 0 else 1) := by
  have np : p ≠ 0 := by rintro rfl; simp at a
  have nq : q ≠ 0 := by rintro rfl; simp at b
  unfold variations; rw [sturmSeq_cons np,sturmSeq_cons nq,List.map_cons,List.map_cons,
    List.signVariations_cons_cons_of_ne_zero _ a b]

lemma three {p q : ℝ[X]} {x : ℝ} (nq : q ≠ 0) (a : p.eval x ≠ 0)
    (b : (-p % q).eval x ≠ 0) (opp : sign (p.eval x) ≠ sign ((-p % q).eval x)) :
    variations p q x = variations (-p % q) (-q % (-p % q)) x + 1 := by
  have np : p ≠ 0 := by rintro rfl; simp at a
  have nr : -p % q ≠ 0 := fun e => b (by rw [e,eval_zero])
  unfold variations; rw [sturmSeq_cons np,sturmSeq_cons nq,sturmSeq_cons nr]
  simp only [List.map_cons]; exact bridge a b opp _ _

/-- Interior zeros never change the count. Skip two entries when the
second vanishes, using the signed remainder identity at that point. -/
theorem locally (p q : ℝ[X]) (x : ℝ) (h : p.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x, variations p q y = variations p q x := by
  have np : p ≠ 0 := by rintro rfl; simp at h
  by_cases nq : q = 0
  · simp [variations,nq,np]
  by_cases b : q.eval x = 0
  · have e := congrArg (eval x) (EuclideanDomain.mod_add_div (-p) q)
    simp only [eval_add,eval_mul,b,zero_mul,add_zero,eval_neg] at e
    have r : (-p % q).eval x ≠ 0 := e.symm ▸ neg_ne_zero.mpr h
    have opp : sign (p.eval x) ≠ sign ((-p % q).eval x) := by
      rw [e]; rcases h.lt_or_gt with l|l
      · rw [sign_neg l,sign_pos (neg_pos.mpr l)]; decide
      rw [sign_pos l,sign_neg (neg_lt_zero.mpr l)]; decide
    filter_upwards [stable h,stable r,locally (-p % q) (-q % (-p % q)) x r] with y a c t
    rw [three nq h r opp,three nq a.2 c.2 (by rw [a.1,c.1]; exact opp),t]
  filter_upwards [stable h,stable b,locally q (-p % q) x b] with y a c t
  rw [two h b,two a.2 c.2,t,a.1,c.1]
termination_by (sturmSeq p q).length
decreasing_by all_goals rw [sturmSeq_cons np,sturmSeq_cons nq]; simp
end Verin.Theory.Sturm
