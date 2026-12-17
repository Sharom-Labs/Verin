module
public import Cedar.Verified.Interval.RealAtan
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Interval
open Enclosure Exp Real

structure Tiny (f : ℝ → ℝ) : Prop where
  origin : f 0 = 0
  derivative : ∀ t, |t| ≤ 1/2 → ∃ g, HasDerivAt f g t ∧ |g-1| ≤ 2*t^2

theorem Tiny.cube {f} (hf : Tiny f) {x} (hx : |x| ≤ 1/2) : |f x-x| ≤ |x|^3 := by
  have mono (s : ℝ) (hs : |s| = 1) : MonotoneOn (fun t => t^3 + s*(f t-t)) (Set.Icc (-1/2) (1/2)) := by
    have d (t : ℝ) (ht : t ∈ Set.Icc (-1/2:ℝ) (1/2)) :
        ∃ v, HasDerivAt (fun t => t^3 + s*(f t-t)) v t ∧ 0 ≤ v := by
      obtain ⟨g,hg,eg⟩ := hf.derivative t (abs_le.mpr ⟨by linarith [ht.1],ht.2⟩)
      refine ⟨_,((hasDerivAt_pow 3 t).add ((hg.sub (hasDerivAt_id' t)).const_mul s)),?_⟩
      have h : |s*(g-1)| ≤ 2*t^2 := by rw [abs_mul,hs,one_mul]; exact eg
      norm_num; linarith [(abs_le.mp h).1,sq_nonneg t]
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht => (d t ht).choose_spec.1.continuousAt.continuousWithinAt)
    · intro t ht; exact (d t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
    intro t ht; obtain ⟨_,h,e⟩ := d t (interior_subset ht); rw [h.deriv]; exact e
  have h0 : (0:ℝ) ∈ Set.Icc (-1/2:ℝ) (1/2) := by constructor <;> norm_num
  have h : x ∈ Set.Icc (-1/2:ℝ) (1/2) := ⟨by linarith [(abs_le.mp hx).1],(abs_le.mp hx).2⟩
  have p := mono 1 abs_one; have n := mono (-1) (by simp)
  rcases le_total 0 x with l|l
  · have a := p h0 h l; have b := n h0 h l; rw [abs_of_nonneg l,abs_le]; simp [hf.origin] at a b; constructor <;> linarith
  · have a := p h h0 l; have b := n h h0 l; rw [abs_of_nonpos l,abs_le]; simp [hf.origin] at a b; constructor <;> linarith

theorem Tiny.bound {f} (hf : Tiny f) {x m r M : ℝ} (mem : |x-m| ≤ r) (le : |m|+r ≤ M) (small : M ≤ 1/2) :
    |f x-f m| ≤ r*(1+2*M^2) := by
  apply slope (g := deriv f) mem (by positivity)
  intro t ht; have a : |t| ≤ M := by linarith [abs_sub_abs_le_abs_sub t m]
  obtain ⟨g,hg,eg⟩ := hf.derivative t (a.trans small); rw [hg.deriv]
  refine ⟨hg,abs_le.mpr ?_⟩
  have b : t^2 ≤ M^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) a 2
  constructor <;> linarith [abs_le.mp eg]

theorem powBand (e : I64) (l h : ℤ) (lo : l ≤ e.val) (hi : e.val < h) :
    dyadic.Dyadic.power_of_two e ⦃ d => Band l h d ∧ real d = unit e.val ⦄ := by
  apply spec_mono (power_unit e); rintro d ⟨hd,ed⟩
  refine ⟨⟨hd.toCanonical,?_,?_⟩,ed⟩
  · rw [ed]; simpa using translate lo 1
  · rw [ed,abs_of_pos (unit_pos _)]; exact (show unit e.val < unit (e.val+1) by
      rw [unit_add,show unit 1 = 2 by simp [unit]]; linarith [unit_pos e.val]).trans_le (unit_mono.mpr hi)

theorem cube {m} (hm : FitsD m) :
    (do let z ← dyadic.Dyadic.is_zero m
        if z then dyadic.Dyadic.ZERO else do
          let j ← balls.top m
          let k ← 3#i64 * j
          dyadic.Dyadic.power_of_two k) ⦃ d => Bounded d ∧ |real m|^3 ≤ real d ⦄ := by
  have := limit_eq; simp only [Enclosure.is_zero (hm.bd (by omega)),bind_ok,decide_eq_true_eq]; split
  · rename_i e; simp [e,zero_def,zero_bound]
  apply spec_bind (top_spec hm (by decide) (by decide)); intro j hj; obtain ⟨l,h,u⟩ := hj (by assumption)
  step as ⟨k,hk⟩; apply spec_mono (power_unit k); rintro d ⟨hd,ed⟩
  refine ⟨hd.bd,(pow_le_pow_left₀ (abs_nonneg _) u.le 3).trans_eq ?_⟩
  rw [ed,show k.val = j.val+j.val+j.val by scalar_tac,unit_add,unit_add]; ring
end Cedar.Verified.Interval
