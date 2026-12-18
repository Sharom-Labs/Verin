module
public import Verin.Theory.SturmJump
public import Mathlib.Topology.LocallyConstant.Basic
@[expose] public section
namespace Verin.Theory.Sturm
open Polynomial Filter Topology

/-- Right-continuous extension. At nonroots and simple roots this is the
ordinary zero-skipping variation count. -/
noncomputable def right (p : ℝ[X]) (hp : p ≠ 0) (x : ℝ) := (jump hp x).choose

theorem rightLimit {p : ℝ[X]} (hp : p ≠ 0) (x : ℝ) :
    ∀ᶠ y in 𝓝[>] x, variations p (derivative p) y = right p hp x := by
  filter_upwards [((jump hp x).choose_spec.2).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y k hy
  change x < y at hy
  rw [k hy.ne']; simp [hy.not_gt,right]

lemma right_eq {p : ℝ[X]} (hp : p ≠ 0) {x : ℝ}
    (h : p.eval x ≠ 0 ∨ (derivative p).eval x ≠ 0) :
    right p hp x = variations p (derivative p) x := ((jump hp x).choose_spec.1 h).symm

lemma nearby (s : Finset ℝ) (x : ℝ) : ∀ᶠ y in 𝓝 x, ∀ z ∈ s, z ≠ x → (z ≤ y ↔ z ≤ x) ∧ y ≠ z := by
  rw [eventually_all_finset]; intro z _
  rcases lt_trichotomy z x with l|e|l
  · filter_upwards [lt_mem_nhds l] with y hy _
    exact ⟨iff_of_true (le_of_lt hy) l.le,(ne_of_lt hy).symm⟩
  · simp [e]
  filter_upwards [gt_mem_nhds l] with y hy _
  exact ⟨iff_of_false (not_le.mpr hy) l.not_ge,ne_of_lt hy⟩

noncomputable def count (s : Finset ℝ) (x : ℝ) := (s.filter (· ≤ x)).card

lemma change {s : Finset ℝ} {x y : ℝ} (h : ∀ z ∈ s, z ≠ x → (z ≤ y ↔ z ≤ x) ∧ y ≠ z) :
    count s x = count s y + if x ∈ s ∧ y < x then 1 else 0 := by
  have e : (∑ z ∈ s, if z ≤ x then 1 else 0 : ℕ) =
      ∑ z ∈ s, ((if z ≤ y then 1 else 0) + if z = x then (if y < x then 1 else 0) else 0) := by
    apply Finset.sum_congr rfl; intro z hz
    by_cases k : z = x
    · subst z; split_ifs <;> first | rfl | omega | grind
    simp [k,(h z hz k).1]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq'] at e
  unfold count; rw [Finset.card_filter,Finset.card_filter,e]; split_ifs <;> grind

/-- Variation plus the number of distinct roots already passed is locally
constant, including at roots of arbitrary positive multiplicity. -/
theorem invariant {p : ℝ[X]} (hp : p ≠ 0) :
    IsLocallyConstant (fun x => right p hp x + count p.roots.toFinset x) := by
  rw [IsLocallyConstant.iff_eventually_eq]; intro x
  filter_upwards [nearby p.roots.toFinset x,(jump hp x).choose_spec.2] with y h k
  by_cases e : y = x
  · subst y; rfl
  have nz : p.eval y ≠ 0 := by
    intro z
    have hy : y ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hp).mpr z)
    exact (h y hy e).2 rfl
  have mem : x ∈ p.roots.toFinset ↔ p.eval x = 0 := by rw [Multiset.mem_toFinset,mem_roots hp]; rfl
  rw [right_eq hp (.inl nz),k e,change h]; simp only [mem,right]; omega

theorem countRoots {p : ℝ[X]} (hp : p ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    right p hp a = right p hp b + (p.roots.toFinset.filter (fun x => a < x ∧ x ≤ b)).card := by
  have e := (invariant hp).apply_eq_of_preconnectedSpace a b
  have t : count p.roots.toFinset b = count p.roots.toFinset a +
      (p.roots.toFinset.filter (fun x => a < x ∧ x ≤ b)).card := by
    unfold count; rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro z _; split_ifs <;> grind
  omega
end Verin.Theory.Sturm
