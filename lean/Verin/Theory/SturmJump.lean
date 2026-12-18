module
public import Verin.Theory.Sturm
@[expose] public section
namespace Verin.Theory.Sturm
open Polynomial Filter Topology SignType

lemma strip {r : ℝ[X]} {x : ℝ} (h : r.eval x ≠ 0) (p q : ℝ[X]) :
    variations (r*p) (r*q) x = variations p q x := by
  have nr : r ≠ 0 := by rintro rfl; simp at h
  unfold variations; rw [sturmSeq_mul_left nr,List.map_map]
  have e : eval x ∘ (fun s => r*s) = (fun a => r.eval x * a) ∘ eval x := by
    funext a; simp
  rw [e,← List.map_map]
  rcases h.lt_or_gt with l|l
  · apply List.signVariations_map_of_sign_eq_neg; intro y; rw [sign_mul,sign_neg l,neg_one_mul]
  apply List.signVariations_map; intro y; rw [sign_mul,sign_pos l,one_mul]

/-- The first two entries after cancelling all common powers at the root.
The second has the sign of the residual factor, even for even multiplicity. -/
lemma factorAt {p : ℝ[X]} (hp : p ≠ 0) {x : ℝ} (hx : p.eval x = 0) :
    ∃ (n : ℕ) (u v : ℝ[X]), p = (X-C x)^n * ((X-C x)*u) ∧
      derivative p = (X-C x)^n * v ∧ u.eval x ≠ 0 ∧ v.eval x ≠ 0 ∧ sign (u.eval x) = sign (v.eval x) := by
  obtain ⟨u,e,h⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp x
  have nu : u.eval x ≠ 0 := fun z => h (dvd_iff_isRoot.mpr z)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos hp).mpr hx).ne'
  rw [hn] at e
  let v := C (↑(n+1:ℕ) : ℝ)*u + (X-C x)*derivative u
  have ev : v.eval x = (↑(n+1:ℕ) : ℝ)*u.eval x := by simp [v]
  have z : (0:ℝ) < ↑(n+1:ℕ) := by positivity
  refine ⟨n,u,v,by rw [e,pow_succ,mul_assoc],?_,nu,by rw [ev]; exact mul_ne_zero z.ne' nu,?_⟩
  · rw [e,derivative_mul,derivative_pow,derivative_X_sub_C,Nat.succ_sub_one,pow_succ]
    unfold v; ring
  rw [ev,sign_mul,sign_pos z,one_mul]

lemma crossing {u v : ℝ[X]} {x y : ℝ} (a : u.eval y ≠ 0) (b : v.eval y ≠ 0)
    (s : sign (u.eval y) = sign (v.eval y)) (k : y ≠ x) :
    variations ((X-C x)*u) v y = variations v (-((X-C x)*u) % v) y + if y < x then 1 else 0 := by
  have nz : ((X-C x)*u).eval y ≠ 0 := by simpa using And.intro (sub_ne_zero.mpr k) a
  rw [two nz b,eval_mul,eval_sub,eval_X,eval_C,sign_mul,s]
  rcases k.lt_or_gt with l|l
  · have ne : -sign (v.eval y) ≠ sign (v.eval y) := by
      have t := sign_ne_zero.mpr b; revert t; cases sign (v.eval y) <;> decide
    rw [sign_neg (sub_neg.mpr l),neg_one_mul,ite_eq_right ne,ite_eq_left l]
  rw [sign_pos (sub_pos.mpr l),one_mul,ite_eq_left rfl,ite_eq_right l.not_gt]

/-- Right-hand value and left-hand increment. At a multiple root the raw
list is all zeros; only assert equality at the centre if it is simple. -/
theorem jump {p : ℝ[X]} (hp : p ≠ 0) (x : ℝ) :
    ∃ n : ℕ, (p.eval x ≠ 0 ∨ (derivative p).eval x ≠ 0 → variations p (derivative p) x = n) ∧
      ∀ᶠ y in 𝓝 x, y ≠ x → variations p (derivative p) y = n + if p.eval x = 0 ∧ y < x then 1 else 0 := by
  by_cases hx : p.eval x = 0
  · obtain ⟨k,u,v,e,d,a,b,s⟩ := factorAt hp hx
    let t := -((X-C x)*u) % v
    refine ⟨variations v t x,?_,?_⟩
    · intro h; have nv := h.resolve_left (not_not.mpr hx)
      have nr : ((X-C x)^k).eval x ≠ 0 := by rw [d,eval_mul] at nv; exact left_ne_zero_of_mul nv
      have z : (X-C x)*u ≠ 0 := fun h => hp (by rw [e,h,mul_zero])
      rw [d,e,strip nr]; unfold variations; rw [sturmSeq_cons z,List.map_cons]
      simp [t]
    filter_upwards [stable a,stable b,locally v t x b] with y c l w hy
    have nr : ((X-C x)^k).eval y ≠ 0 := by rw [eval_pow,eval_sub,eval_X,eval_C]; exact pow_ne_zero _ (sub_ne_zero.mpr hy)
    simp only [hx,true_and] -- simplify the jump indicator before rewriting p
    rw [d,e,strip nr,crossing c.2 l.2 (by rw [c.1,l.1,s]) hy,w]
  refine ⟨_,fun _ => rfl,?_⟩
  filter_upwards [locally p (derivative p) x hx] with y h _; simp [hx,h]
end Verin.Theory.Sturm
