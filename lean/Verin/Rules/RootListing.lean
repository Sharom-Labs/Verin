module
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

/-! `root(p, i)` is entry `i`, counted from 0, of the one list that holds the
    complex roots of `p`, each as often as its multiplicity, in the order
    below. The polynomial and the index are literals, so the call has no
    undefined operand. -/
@[expose] public section
namespace Verin.Rules
open Polynomial

/-- Real roots come first, in increasing order. The others are ordered by
    their real part, then by the size of their imaginary part; of two
    conjugates the one with the negative imaginary part comes first. -/
def RootBefore (z w : ℂ) : Prop :=
  (z.im = 0 ∧ (w.im ≠ 0 ∨ z.re ≤ w.re)) ∨
    (z.im ≠ 0 ∧ w.im ≠ 0 ∧ (z.re < w.re ∨
      (z.re = w.re ∧ (|z.im| < |w.im| ∨ (|z.im| = |w.im| ∧ z.im ≤ w.im)))))

/-- `zs` lists the complex roots of `p` with their multiplicities, in order. -/
structure RootListing (p : ℚ[X]) (zs : List ℂ) : Prop where
  roots : (zs : Multiset ℂ) = p.aroots ℂ
  sorted : zs.Pairwise RootBefore

theorem rootBeforeAntisymm {z w : ℂ} (h : RootBefore z w) (k : RootBefore w z) : z = w := by
  unfold RootBefore at h k
  rcases h with ⟨hz, h⟩ | ⟨hz, hw, h⟩
  · rcases k with ⟨hw, k⟩ | ⟨_, hz', _⟩
    · rcases h with h | h
      · exact absurd hw h
      · rcases k with k | k
        · exact absurd hz k
        · exact Complex.ext (le_antisymm h k) (hz.trans hw.symm)
    · exact absurd hz hz'
  · rcases k with ⟨hw', _⟩ | ⟨_, _, k⟩
    · exact absurd hw' hw
    · rcases h with h | ⟨hr, h⟩
      · rcases k with k | ⟨kr, _⟩
        · exact (lt_asymm h k).elim
        · exact (h.ne kr.symm).elim
      · rcases k with k | ⟨_, k⟩
        · exact (k.ne hr.symm).elim
        · rcases h with h | ⟨ha, h⟩
          · rcases k with k | ⟨ka, _⟩
            · exact (lt_asymm h k).elim
            · exact (h.ne ka.symm).elim
          · rcases k with k | ⟨_, k⟩
            · exact (k.ne ha.symm).elim
            · exact Complex.ext hr (le_antisymm h k)

/-- The index determines the root. -/
theorem rootListingUnique {p : ℚ[X]} {zs ws : List ℂ} (h : RootListing p zs)
    (k : RootListing p ws) : zs = ws :=
  (Multiset.coe_eq_coe.mp (h.roots.trans k.roots.symm)).eq_of_pairwise
    (fun _ _ _ _ => rootBeforeAntisymm) h.sorted k.sorted

/-- A nonzero factor changes neither the roots nor their order: clearing
    denominators, dividing by the content, and making the leading
    coefficient positive keep the index. -/
theorem canonicalRootPolynomial {p q : ℚ[X]} {u : ℚ} (hu : u ≠ 0) (h : p = C u * q)
    (zs : List ℂ) : RootListing p zs ↔ RootListing q zs := by
  have hc : algebraMap ℚ ℂ u ≠ 0 := by
    rw [eq_ratCast]
    exact Rat.cast_ne_zero.mpr hu
  have e : p.aroots ℂ = q.aroots ℂ := by
    rw [h, aroots_def, aroots_def, Polynomial.map_mul, Polynomial.map_C, roots_C_mul _ hc]
  exact ⟨fun ⟨r, s⟩ => ⟨r.trans e, s⟩, fun ⟨r, s⟩ => ⟨r.trans e.symm, s⟩⟩

/-- `a x + c` has one root, at index 0. -/
theorem linearRootInRadicals {a c : ℚ} (ha : a ≠ 0) (zs : List ℂ) :
    RootListing (C a * X + C c) zs ↔ zs = [((-c / a : ℚ) : ℂ)] := by
  have hc : algebraMap ℚ ℂ a ≠ 0 := by
    rw [eq_ratCast]
    exact Rat.cast_ne_zero.mpr ha
  have v : -((algebraMap ℚ ℂ a)⁻¹ * algebraMap ℚ ℂ c) = ((-c / a : ℚ) : ℂ) := by
    simp only [eq_ratCast]
    push_cast
    ring
  have e : (C a * X + C c : ℚ[X]).aroots ℂ = {((-c / a : ℚ) : ℂ)} := by
    rw [aroots_def, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_C, roots_C_mul_X_add_C _ hc, v]
  constructor
  · rintro ⟨r, _⟩
    exact Multiset.coe_eq_singleton.mp (r.trans e)
  · rintro rfl
    exact ⟨(Multiset.coe_singleton _).trans e.symm, List.pairwise_singleton _ _⟩

end Verin.Rules
