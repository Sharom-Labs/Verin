module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! Distinct complex roots from a common divisor with a Bézout witness.
No normalization choice (or factorization algorithm) enters the argument. -/
@[expose] public noncomputable section
open Polynomial
namespace Cedar.Verified.Checking.Solutions

variable {p g a b s t : ℂ[X]}

theorem distinct_count (hp : p ≠ 0) (pa : p = g * a) (db : derivative p = g * b)
    (bez : s * p + t * derivative p = g) :
    p.roots.toFinset.card = p.natDegree - g.natDegree := by
  classical
  have hg : g ≠ 0 := left_ne_zero_of_mul (pa ▸ hp : g * a ≠ 0)
  have split : p.roots = g.roots + p.roots.dedup := by
    apply Multiset.ext.mpr
    intro x
    rw [Multiset.count_add, Multiset.count_dedup,count_roots,count_roots]
    have le : g.rootMultiplicity x ≤ p.rootMultiplicity x :=
      (le_rootMultiplicity_iff hp).mpr ((g.pow_rootMultiplicity_dvd x).trans ⟨a,pa⟩)
    split
    · rename_i h
      have root := (mem_roots hp).mp h
      have pos := (rootMultiplicity_pos hp).mpr root
      have nd := derivative_ne_zero.mpr (ne_of_gt (Multiset.card_pos.mpr (show p.roots ≠ 0 from fun hz => by simp [hz] at h) |>.trans_le (card_roots' p)))
      have upper : g.rootMultiplicity x ≤ (derivative p).rootMultiplicity x :=
        (le_rootMultiplicity_iff nd).mpr ((g.pow_rootMultiplicity_dvd x).trans ⟨b,db⟩)
      have eq := derivative_rootMultiplicity_of_root root
      have lower : (derivative p).rootMultiplicity x ≤ g.rootMultiplicity x := by
        apply (le_rootMultiplicity_iff hg).mpr
        rw [← bez]
        exact dvd_add (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff hp).mp (by omega)) _)
          (dvd_mul_of_dvd_right ((derivative p).pow_rootMultiplicity_dvd x) _)
      omega
    · rename_i h
      have z := rootMultiplicity_eq_zero (mt (mem_roots hp).mpr h)
      omega
  have size := congrArg Multiset.card split
  rw [Multiset.card_add,← (IsAlgClosed.splits p).natDegree_eq_card_roots,
    ← (IsAlgClosed.splits g).natDegree_eq_card_roots] at size
  change p.roots.dedup.card = _
  omega
