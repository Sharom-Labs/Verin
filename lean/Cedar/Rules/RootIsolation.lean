module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Cedar.Theory.SturmChain
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue

/-! Root isolation for exact algebraic numbers (`root(#1 ↦ p(#1), k)`, see
    docs/design/algebraic-numbers.md). An isolating interval is certified by
    a sign change (a root exists, `signChangeRoot`) and a bound of one on the
    roots inside (no second root, `isolatedRoot`). The bound comes from
    Descartes' rule of signs (Mathlib's `roots_countP_pos_le_signVariations`,
    restated as `descartesAtMostOne`) after the search's Möbius transform of
    the interval to `(0, ∞)`, or from Sturm's count. `sturmDistinctRoots` proves the count for arbitrary
    multiplicity; `realRootIsolationCertificate` handles a real box from
    the exact checker, allowing positive rescaling by pseudo-division. -/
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

open Cedar.Theory.Sturm

/-- Sturm's theorem on (a,b]. Use the right limit at multiple roots:
there all entries vanish by `sturmCommonRoot`, so deleting zeros alone
would not give the theorem. No square-freeness assumption in the interior. -/
theorem sturmDistinctRoots {p : ℝ[X]} (hp : p ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    right p hp a - right p hp b = (p.roots.toFinset.filter (fun x => a < x ∧ x ≤ b)).card := by
  rw [countRoots hp hab,Nat.add_sub_cancel_left]

/-- Ordinary zero-skipping variations, including simple endpoints. -/
theorem sturmVariations {p : ℝ[X]} (hp : p ≠ 0) {a b : ℝ} (hab : a ≤ b)
    (ha : p.eval a ≠ 0 ∨ (derivative p).eval a ≠ 0)
    (hb : p.eval b ≠ 0 ∨ (derivative p).eval b ≠ 0) :
    variations p (derivative p) a - variations p (derivative p) b =
      (p.roots.toFinset.filter (fun x => a < x ∧ x ≤ b)).card := by
  rw [← right_eq hp ha,← right_eq hp hb]; exact sturmDistinctRoots hp hab

/-- The two real cases in `one_root`: an exact point or a nondegenerate
interval with root-free ends and a count of one. Closed-box uniqueness
also identifies any independently verified zero inside the box. -/
theorem realRootIsolationCertificate (p : ℝ[X]) (a b : ℝ)
    (h : (a = b ∧ p.eval a = 0) ∨ (a < b ∧ p.eval a ≠ 0 ∧ p.eval b ≠ 0 ∧
      ∃ l, Chain p (derivative p) l ∧
        (l.map (eval a)).signVariations - (l.map (eval b)).signVariations = 1)) :
    ∃! x, x ∈ Set.Icc a b ∧ p.eval x = 0 := by
  rcases h with ⟨rfl,z⟩|⟨hab,ha,hb,l,c,h⟩
  · exact ⟨a,⟨⟨le_rfl,le_rfl⟩,z⟩,fun x hx => hx.1.2.antisymm hx.1.1⟩
  have hp : p ≠ 0 := by rintro rfl; simp at ha
  rw [c.variations_eq,c.variations_eq,sturmVariations hp hab.le (.inl ha) (.inl hb)] at h
  obtain ⟨x,e⟩ := Finset.card_eq_one.mp h
  have k (y : ℝ) : y ∈ Set.Icc a b ∧ p.eval y = 0 ↔ y = x := by
    rw [← (Finset.mem_singleton : y ∈ ({x} : Finset ℝ) ↔ y = x),← e,Finset.mem_filter,Multiset.mem_toFinset,mem_roots hp,
      IsRoot.def,Set.mem_Icc]; grind
  exact ⟨x,(k x).mpr rfl,fun y => (k y).mp⟩

end Cedar.Rules
