module
public import Verin.Theory.Edge
public import Verin.Theory.ArgumentPrinciple
@[expose] public section
namespace Verin.Theory.Winding
open Real Polynomial SignType Verin.Theory.Sturm Rect

/-- A decided edge: after clearing denominators, p is the imaginary part,
q the real part. The last chain entry (a gcd) has no zero along this edge,
so in particular some entry is nonzero at each parameter. -/
def EdgeIndex (f : ℂ[X]) (a b : ℂ) (n : ℤ) : Prop :=
  ∃ (p q : ℝ[X]) (c : ℝ) (l : List ℝ[X]), 0 < c ∧
    (∀ t : ℝ, p.eval t = (c * f.eval (edge a b t) : ℂ).im) ∧
    (∀ t : ℝ, q.eval t = (c * f.eval (edge a b t) : ℂ).re) ∧
    p.eval 0 ≠ 0 ∧ p.eval 1 ≠ 0 ∧ Chain p q l ∧
    (∀ t ∈ unitInterval, ∃ r ∈ l, r.eval t ≠ 0) ∧
    n = ((l.map (eval 0)).signVariations : ℤ) - (l.map (eval 1)).signVariations

lemma chainNonzero {p q : ℝ[X]} {l} (h : Chain p q l) (x : ℝ)
    (nz : ∃ r ∈ l, r.eval x ≠ 0) (a : p.eval x = 0) (b : q.eval x = 0) : False := by
  obtain ⟨r,hr,nr⟩ := nz
  have s := h.signs x (f := p) (g := q) zero_lt_one zero_lt_one (by simp) (by simp)
  have mem : sign (r.eval x) ∈ (l.map (eval x)).map sign := List.mem_map_of_mem (List.mem_map_of_mem hr)
  rw [s] at mem
  obtain ⟨_,m,e⟩ := List.mem_map.mp mem; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
  have z : u.eval x = 0 := dvd_iff_isRoot.mp
    (dvd_of_mem_sturmSeq (dvd_iff_isRoot.mpr a) (dvd_iff_isRoot.mpr b) hu)
  rw [z,sign_zero] at e; exact sign_ne_zero.mpr nr e.symm

lemma upperScale {c : ℝ} (hc : 0 < c) (z : ℂ) : upper (c*z) = upper z := by
  simp only [upper,Complex.im_ofReal_mul,← mul_neg,Complex.arg_real_mul _ hc,
    mul_eq_zero,hc.ne',false_or,mul_neg_iff,hc,hc.not_gt,true_and,false_and,or_false]

/-- The doubled continuous change is the signed variation drop times 2π
plus a corner potential. No transversality assumption on the edge. -/
theorem EdgeIndex.turn {f a b n} (h : EdgeIndex f a b n) :
    (∀ t ∈ unitInterval, f.eval (edge a b t) ≠ 0) ∧
    Turn ((fun z => f.eval z) ∘ edge a b)
      (2*upper (f.eval b) - 2*upper (f.eval a) + n*(2*π)) := by
  obtain ⟨p,q,c,l,hc,i,r,u,_,chain,good,rfl⟩ := h
  have nz : ∀ t ∈ unitInterval, f.eval (edge a b t) ≠ 0 := by
    intro t ht e; exact chainNonzero chain t (good t ht) (by simp [i,e]) (by simp [r,e])
  let z := fun t => (c:ℂ)*f.eval (edge a b t)
  have ct : Continuous z := continuous_const.mul (f.continuous.comp (edgeContinuous a b))
  have np : p ≠ 0 := by rintro rfl; simp at u
  have k (t) (ht : t ∈ unitInterval) : z t ≠ 0 := mul_ne_zero (by exact_mod_cast hc.ne') (nz t ht)
  refine ⟨nz,phase p q z,fun t ht => (phaseContinuous ct np i r (k t ht)).continuousWithinAt,?_,?_⟩
  · intro t ht; rw [phaseAngle p q z t (k t ht)]; simp [z,Complex.arg_real_mul _ hc]
  rw [chain.variations_eq,chain.variations_eq]; simp only [phase,z,finish,start,upperScale hc]
  push_cast; ring
end Verin.Theory.Winding
