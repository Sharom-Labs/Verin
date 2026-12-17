module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Algebra.Polynomial.Sturm.Sequence
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue

/-! Root isolation for exact algebraic numbers (`root(#1 ↦ p(#1), k)`, see
    docs/design/algebraic-numbers.md). An isolating interval is certified by
    a sign change (a root exists, `signChangeRoot`) and a bound of one on the
    roots inside (no second root, `isolatedRoot`). The bound comes from
    Descartes' rule of signs (Mathlib's `roots_countP_pos_le_signVariations`,
    restated as `descartesAtMostOne`) after the search's Möbius transform of
    the interval to `(0, ∞)`, or from Sturm's count. The Sturm chains the
    search evaluates are Mathlib's `sturmSeq`; Sturm's counting theorem is
    not in Mathlib yet, so counts stay numerically checked (`root_counts`),
    while the degenerate cases the search refuses are proved here
    (`sturmCommonRoot`: a common root of `p` and `q` zeroes the whole chain,
    so a chain without a vanishing entry at `x` has no common root there). -/
public section
namespace Cedar.Rules

open Polynomial

/-- A real polynomial with values of opposite signs at the ends of an
    interval has a root strictly inside. -/
theorem signChangeRoot (p : ℝ[X]) {a b : ℝ} (hab : a ≤ b)
    (hsign : p.eval a * p.eval b < 0) : ∃ x ∈ Set.Ioo a b, p.eval x = 0 := by
  have hcont : ContinuousOn (fun x => p.eval x) (Set.Icc a b) :=
    p.continuous.continuousOn
  rcases mul_neg_iff.mp hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have := intermediate_value_Ioo' hab hcont
    exact this ⟨hb, ha⟩
  · have := intermediate_value_Ioo hab hcont
    exact this ⟨ha, hb⟩

/-- Descartes' rule of signs: at most one sign variation, at most one
    positive root (counted with multiplicity). -/
theorem descartesAtMostOne (p : ℝ[X]) (h : p.signVariations ≤ 1) :
    p.roots.countP (0 < ·) ≤ 1 :=
  (roots_countP_pos_le_signVariations p).trans h

/-- An interval with a sign change and at most one root inside (counted
    with multiplicity among `p.roots`) isolates exactly one root. -/
theorem isolatedRoot (p : ℝ[X]) {a b : ℝ} (hab : a ≤ b)
    (hsign : p.eval a * p.eval b < 0)
    (hcount : p.roots.countP (fun x => a < x ∧ x < b) ≤ 1) :
    ∃! x, x ∈ Set.Ioo a b ∧ p.eval x = 0 := by
  obtain ⟨x, hx, hroot⟩ := signChangeRoot p hab hsign
  refine ⟨x, ⟨hx, hroot⟩, ?_⟩
  rintro y ⟨hy, hyroot⟩
  by_contra hne
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hsign
  have hxmem : x ∈ p.roots := (mem_roots hp).mpr hroot
  have hymem : y ∈ p.roots := (mem_roots hp).mpr hyroot
  have hpair : ({x, y} : Multiset ℝ) ≤ p.roots.filter (fun z => a < z ∧ z < b) := by
    rw [Multiset.le_iff_subset (by simp [Ne.symm hne])]
    intro z hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Multiset.mem_filter.mpr ⟨hxmem, hx⟩
    · exact Multiset.mem_filter.mpr ⟨hymem, hy⟩
  have hcard := Multiset.card_le_card hpair
  rw [Multiset.countP_eq_card_filter] at hcount
  simp at hcard
  omega

/-- A common root of `p` and `q` is a root of every entry of their Sturm
    chain (Mathlib's `dvd_of_mem_sturmSeq` with the divisor `X - x`). -/
theorem sturmCommonRoot {p q s : ℝ[X]} {x : ℝ} (hp : p.eval x = 0)
    (hq : q.eval x = 0) (hs : s ∈ sturmSeq p q) : s.eval x = 0 := by
  have hdvd : X - C x ∣ s :=
    dvd_of_mem_sturmSeq (dvd_iff_isRoot.mpr hp) (dvd_iff_isRoot.mpr hq) hs
  exact dvd_iff_isRoot.mp hdvd

/-- The Sturm chain of a nonzero polynomial starts with the polynomial. -/
theorem sturmChainStart {p q : ℝ[X]} (hp : p ≠ 0) :
    (sturmSeq p q).head? = some p :=
  head?_sturmSeq hp

end Cedar.Rules
