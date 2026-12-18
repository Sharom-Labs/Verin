module
public import Verin.Theory.Index
@[expose] public section
namespace Verin.Rules
open Polynomial Real Verin.Theory.Winding

/-- The four signed edge indices in `complex_root_count`, starting with
the bottom edge and proceeding counterclockwise. -/
theorem rectangleRootCount {f : ℂ[X]} {s : Rect} {a b c d : ℤ}
    (ab : EdgeIndex f s.bl s.br a) (bc : EdgeIndex f s.br s.tr b)
    (cd : EdgeIndex f s.tr s.tl c) (da : EdgeIndex f s.tl s.bl d) :
    a+b+c+d = 2 * (f.roots.countP s.inside : ℤ) := by
  have w := Rect.argumentPrinciple f (s := s) ⟨ab.turn.1,bc.turn.1,cd.turn.1,da.turn.1⟩
  have t : s.Circuit (fun z => f.eval z) ((a+b+c+d : ℤ)*(2*π)) :=
    ⟨_,_,_,_,ab.turn.2,bc.turn.2,cd.turn.2,da.turn.2,by push_cast; ring⟩
  have e := t.unique w
  have u : ((a+b+c+d : ℤ) : ℝ) = 2 * (f.roots.countP s.inside : ℝ) := by
    apply mul_right_cancel₀ (show (2:ℝ)*π ≠ 0 by positivity); rw [e]; ring
  exact_mod_cast u

/-- A decided non-real box with a count of one contains exactly one root. -/
theorem complexRootIsolationCertificate {f : ℂ[X]} {s : Rect} {a b c d : ℤ}
    (ab : EdgeIndex f s.bl s.br a) (bc : EdgeIndex f s.br s.tr b)
    (cd : EdgeIndex f s.tr s.tl c) (da : EdgeIndex f s.tl s.bl d)
    (h : a+b+c+d = 2) : ∃! z, s.inside z ∧ f.eval z = 0 := by
  have t := rectangleRootCount ab bc cd da
  have n : f.roots.countP s.inside = 1 := by omega
  have nf : f ≠ 0 := by rintro rfl; simp at n
  rw [Multiset.countP_eq_card_filter] at n
  obtain ⟨z,e⟩ := Multiset.card_eq_one.mp n
  have k (w : ℂ) : s.inside w ∧ f.eval w = 0 ↔ w = z := by
    rw [← (Multiset.mem_singleton : w ∈ ({z} : Multiset ℂ) ↔ w = z),← e,Multiset.mem_filter,
      mem_roots nf,IsRoot.def,and_comm]
  exact ⟨z,(k z).mpr rfl,fun w => (k w).mp⟩
end Verin.Rules
