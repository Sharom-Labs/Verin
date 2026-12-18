module
public import Verin.Theory.Turn
public import Mathlib.Analysis.Complex.Polynomial.Basic
@[expose] public section
namespace Verin.Theory.Winding
open Real Polynomial
open Complex (I)

structure Rect where
  l : ℝ
  r : ℝ
  b : ℝ
  u : ℝ
  lr : l < r
  bu : b < u

namespace Rect
variable (s : Rect)

def inside (w : ℂ) := s.l < w.re ∧ w.re < s.r ∧ s.b < w.im ∧ w.im < s.u
noncomputable instance (w : ℂ) : Decidable (s.inside w) := by unfold inside; infer_instance

def bl : ℂ := ⟨s.l,s.b⟩
def br : ℂ := ⟨s.r,s.b⟩
def tr : ℂ := ⟨s.r,s.u⟩
def tl : ℂ := ⟨s.l,s.u⟩

noncomputable def edge (a b : ℂ) (t : ℝ) := a + t * (b-a)

@[simp] lemma start (a b : ℂ) : edge a b 0 = a := by simp [edge]
@[simp] lemma finish (a b : ℂ) : edge a b 1 = b := by simp [edge]

lemma edgeContinuous (a b : ℂ) : Continuous (edge a b) := by unfold edge; fun_prop

def All (P : ℂ → Prop) :=
  (∀ t ∈ unitInterval, P (edge s.bl s.br t)) ∧ (∀ t ∈ unitInterval, P (edge s.br s.tr t)) ∧
  (∀ t ∈ unitInterval, P (edge s.tr s.tl t)) ∧ (∀ t ∈ unitInterval, P (edge s.tl s.bl t))

def Circuit (f : ℂ → ℂ) (d : ℝ) := ∃ a b c e : ℝ,
  Turn (f ∘ edge s.bl s.br) a ∧ Turn (f ∘ edge s.br s.tr) b ∧
  Turn (f ∘ edge s.tr s.tl) c ∧ Turn (f ∘ edge s.tl s.bl) e ∧ d = a+b+c+e

variable {s}
lemma Circuit.unique {f d e} (h : s.Circuit f d) (k : s.Circuit f e) : d = e := by
  obtain ⟨_,_,_,_,a,b,c,u,rfl⟩ := h; obtain ⟨_,_,_,_,l,m,n,v,rfl⟩ := k
  rw [a.unique l,b.unique m,c.unique n,u.unique v]

lemma Circuit.mul {f g d e} (h : s.Circuit f d) (k : s.Circuit g e)
    (nz : s.All fun z => f z * g z ≠ 0) : s.Circuit (fun z => f z * g z) (d+e) := by
  obtain ⟨_,_,_,_,a,b,c,u,rfl⟩ := h; obtain ⟨_,_,_,_,l,m,n,v,rfl⟩ := k
  exact ⟨_,_,_,_,a.mul l nz.1,b.mul m nz.2.1,c.mul n nz.2.2.1,u.mul v nz.2.2.2,by ring⟩

lemma All.imp {P Q : ℂ → Prop} (h : s.All P) (i : ∀ z, P z → Q z) : s.All Q :=
  ⟨fun t ht => i _ (h.1 t ht),fun t ht => i _ (h.2.1 t ht),
   fun t ht => i _ (h.2.2.1 t ht),fun t ht => i _ (h.2.2.2 t ht)⟩

lemma linearEdge (a b w : ℂ) : Continuous ((fun z => z-w) ∘ edge a b) :=
  (edgeContinuous a b).sub continuous_const

lemma outside {w : ℂ} (h : ¬s.inside w) (nz : s.All fun z => z-w ≠ 0) :
    s.Circuit (fun z => z-w) 0 := by
  have side : ∃ r : ℂ, r ≠ 0 ∧ s.All fun z => 0 ≤ (r*(z-w)).re := by
    unfold inside at h
    have a := s.lr; have b := s.bu
    have cases : w.re ≤ s.l ∨ s.r ≤ w.re ∨ w.im ≤ s.b ∨ s.u ≤ w.im := by grind
    rcases cases with l|l|l|l
    case' inl => refine ⟨1,one_ne_zero,?_⟩
    case' inr.inl => refine ⟨-1,neg_ne_zero.mpr one_ne_zero,?_⟩
    case' inr.inr.inl => refine ⟨-I,neg_ne_zero.mpr Complex.I_ne_zero,?_⟩
    case' inr.inr.inr => refine ⟨I,Complex.I_ne_zero,?_⟩
    all_goals
      simp only [All]; refine ⟨?_,?_,?_,?_⟩ <;> intro t ht <;>
        simp [edge,bl,br,tl,tr] <;> nlinarith [ht.1,ht.2]
  obtain ⟨r,nr,k⟩ := side
  have rot (a b : ℂ) (l : ∀ t ∈ unitInterval, 0 ≤ (r*(edge a b t-w)).re)
      (n : ∀ t ∈ unitInterval, edge a b t-w ≠ 0) :=
    rotate (linearEdge a b w) (r := r) (by
      intro t ht; rw [Complex.mem_slitPlane_iff]; by_contra! e
      exact mul_ne_zero nr (n t ht) (Complex.ext (e.1.antisymm (l t ht)) e.2))
  refine ⟨_,_,_,_,rot _ _ k.1 nz.1,rot _ _ k.2.1 nz.2.1,rot _ _ k.2.2.1 nz.2.2.1,
    rot _ _ k.2.2.2 nz.2.2.2,?_⟩
  simp

/-- Inside, the left edge alone crosses the principal cut. Use the opposite
chart there. The two chart transitions contribute 4π in doubled angle. -/
lemma interior {w : ℂ} (h : s.inside w) : s.Circuit (fun z => z-w) (4*π) := by
  obtain ⟨l,r,b,u⟩ := h
  refine ⟨_,_,_,_,principal (linearEdge s.bl s.br w) ?_,principal (linearEdge s.br s.tr w) ?_,
    principal (linearEdge s.tr s.tl w) ?_,rotate (linearEdge s.tl s.bl w) (r := -1) ?_,?_⟩
  · intro t _; apply Complex.mem_slitPlane_iff.mpr; right; simp [edge,bl,br,sub_ne_zero.mpr b.ne]
  · intro t _; apply Complex.mem_slitPlane_iff.mpr; left; simp [edge,br,tr,r]
  · intro t _; apply Complex.mem_slitPlane_iff.mpr; right; simp [edge,tr,tl,sub_ne_zero.mpr u.ne']
  · intro t _; apply Complex.mem_slitPlane_iff.mpr; left; simp [edge,tl,bl,l]
  · simp only [Function.comp_apply,start,finish,neg_one_mul]
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (x := s.bl-w) (by simp [bl,b]),
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos (x := s.tl-w) (by simp [tl,u])]; ring

lemma linear {w : ℂ} (nz : s.All fun z => z-w ≠ 0) :
    s.Circuit (fun z => z-w) (if s.inside w then 4*π else 0) := by
  split
  · exact interior (by assumption)
  exact outside (by assumption) nz
end Rect
end Verin.Theory.Winding
