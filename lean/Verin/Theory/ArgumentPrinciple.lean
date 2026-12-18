module
public import Verin.Theory.Rectangle
@[expose] public section
namespace Verin.Theory.Winding.Rect
open Real Polynomial
variable {s : Rect}

lemma constant (s : Rect) (a : ℂ) : s.Circuit (fun _ => a) 0 := by
  have h : Turn (fun _ => a) 0 := ⟨fun _ => 2*a.arg,continuousOn_const,fun _ _ => rfl,sub_self _⟩
  exact ⟨0,0,0,0,h,h,h,h,by norm_num⟩

/-- Polynomial argument principle on a counterclockwise rectangle. Split off
linear factors; each contributes exactly one turn iff its root is inside.
Use the multiset of roots: no assumption of simplicity. -/
theorem argumentPrinciple (p : ℂ[X]) (nz : s.All fun z => p.eval z ≠ 0) :
    s.Circuit (fun z => p.eval z) ((p.roots.countP s.inside : ℝ) * (4 * π)) := by
  by_cases h : p.degree = 0
  · rw [eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by rw [natDegree, h]; rfl)]
    simpa using constant s (p.coeff 0)
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_root p h
  obtain ⟨q,e⟩ := dvd_iff_isRoot.mpr hw
  have np : p ≠ 0 := by
    intro z; exact nz.1 0 (by simp [unitInterval]) (by rw [z,eval_zero])
  have nk : (X-C w)*q ≠ 0 := e ▸ np
  have k : s.All fun z => (z-w)*q.eval z ≠ 0 := by simpa [e] using nz
  have a := linear (s := s) (w := w) (k.imp fun _ t => left_ne_zero_of_mul t)
  have b := argumentPrinciple q (k.imp fun _ t => right_ne_zero_of_mul t)
  have t := a.mul b k
  rw [e,roots_mul nk,roots_X_sub_C,Multiset.countP_add]
  simp only [eval_mul,eval_sub,eval_X,eval_C]
  convert t using 1
  rw [show ({w} : Multiset ℂ) = w ::ₘ 0 from rfl,Multiset.countP_cons]
  by_cases l : s.inside w <;> simp [l]; ring
termination_by p.natDegree
decreasing_by
  rw [e,natDegree_mul (left_ne_zero_of_mul nk) (right_ne_zero_of_mul nk),natDegree_X_sub_C]; omega
end Verin.Theory.Winding.Rect
