module
public import Cedar.Verified.Checking.ComplexIsolation.Answer

@[expose] public noncomputable section
open Aeneas Std Result Polynomial
open cedar_checking.core.isolation.complex cedar_checking.core.solutions
namespace Cedar.Verified.Checking.ComplexIsolation
open Isolation Returned Claim
open scoped ComplexConjugate
variable {env : Environment} {run : Poly.Exec} {lits : LitTable}

/-- The two calls of the extracted enclosure checker justify transplanting
an interior root from a proposed rectangle into the original payload. -/
theorem interior_of_contained {a b : Rectangle} {z : ℂ}
    (na : NormalRectangle a) (nb : NormalRectangle b)
    (re : cedar_checking.core.isolation.contains a.re b.re run = ok (.Ok true))
    (im : cedar_checking.core.isolation.contains a.im b.im run = ok (.Ok true))
    (hz : z ∈ Interior b) : z ∈ Interior a := by
  have ordered (a : Box) {x : ℝ} (hx : val a.lo < x ∧ x < val a.hi) : val a.lo ≤ val a.hi :=
    (hx.1.trans hx.2).le
  have r := ordered b.re hz.1
  have i := ordered b.im hz.2
  exact ⟨⟨(contains_sound na.1 nb.1 re ⟨le_rfl,r⟩).1.trans_lt hz.1.1,
      hz.1.2.trans_le (contains_sound na.1 nb.1 re ⟨r,le_rfl⟩).2⟩,
      (contains_sound na.2 nb.2 im ⟨le_rfl,i⟩).1.trans_lt hz.2.1,
      hz.2.2.trans_le (contains_sound na.2 nb.2 im ⟨i,le_rfl⟩).2⟩

/-- No trust is placed in how the center, multiplier, radius or subbox
was proposed. Only the local contraction and two inclusions are used. -/
theorem refined_root {p : Coeffs} {a b : Rectangle} {hint : Newton}
    (table : Table env lits) (na : NormalRectangle a) (nb : NormalRectangle b)
    (nc : Canonical hint.center) (nr : Normal hint.radius) (ns : Canonical hint.step)
    (re : cedar_checking.core.isolation.contains a.re b.re run = ok (.Ok true))
    (im : cedar_checking.core.isolation.contains a.im b.im run = ok (.Ok true))
    (h : isolate p b hint lits run = ok (.Ok true)) :
    ∃ z ∈ (rectangleCell a).inner, (Solutions.polynomial env p).IsRoot z := by
  obtain ⟨z,hz,root⟩ := rect_cell_root (isolate_sound table nb nc nr ns h)
  exact ⟨z,interior_of_contained na nb re im hz,root⟩

theorem conjugate_cell {p : ℝ[X]} {a b : Rectangle}
    (re : val a.re.lo = val b.re.lo ∧ val a.re.hi = val b.re.hi)
    (im : val a.im.lo = -val b.im.hi ∧ val a.im.hi = -val b.im.lo)
    (h : ∃ z ∈ (rectangleCell a).inner, (p.map Complex.ofRealHom).IsRoot z) :
    ∃ z ∈ (rectangleCell b).inner, (p.map Complex.ofRealHom).IsRoot z := by
  obtain ⟨z,hz,root⟩ := h
  exact ⟨conj z,mirror_inside re im hz,mirror_root root⟩

theorem disjoint_inner {a b : Cell} (h : Disjoint a.inner b.region) : Disjoint a.inner b.inner :=
  h.mono_right b.subset

theorem real_separated {a b : Box} (na : NormalBox a) (nb : NormalBox b)
    (h : cedar_checking.core.isolation.separated a b run = ok (.Ok true)) :
    Disjoint (realCell a).inner (realCell b).inner := by
  rw [Set.disjoint_left]
  exact fun z za zb => (separated_sound na nb h za.2 zb.2).false

/-- One rectangle root for each unit of degree gives both exhaustion and
count one in each original box, including exclusion of boundary roots. -/
theorem rectangles_sound {p : ℂ[X]} {areas : List Rectangle}
    (hp : p ≠ 0) (number : areas.length = p.natDegree)
    (root : ∀ a ∈ areas, ∃ z ∈ Interior a, p.IsRoot z)
    (apart : areas.Pairwise (fun a b => a ≠ b ∧ Disjoint (Interior a) (Region b) ∧
      Disjoint (Interior b) (Region a))) :
    let cells := areas.map rectangleCell
    (cells.map (picked p) : Multiset ℂ) = p.roots ∧
      ∀ a ∈ areas, (∃! z, z ∈ Region a ∧ p.IsRoot z) ∧
        p.roots.count (picked p (rectangleCell a)) = 1 := by
  classical
  dsimp only
  have cover : Cover p (areas.map rectangleCell) := by
    refine ⟨?_,?_,by simp [number]⟩
    · rintro _ hc
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
      exact root a ha
    · rw [List.pairwise_map]
      exact apart.imp (fun h => disjoint_inner h.2.1)
  refine ⟨(cover_sound hp cover).2,fun a ha => ?_⟩
  apply original_complex_singleton hp cover (List.mem_map.mpr ⟨a,ha,rfl⟩)
  intro d hd ne
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hd
  have different : b ≠ a := fun e => ne (congrArg rectangleCell e)
  let R := fun x y : Rectangle => Disjoint (Interior x) (Region y) ∧
    Disjoint (Interior y) (Region x)
  have : Std.Symm R := ⟨fun _ _ h => ⟨h.2,h.1⟩⟩
  have pairs : areas.Pairwise R := apart.imp (fun h => h.2)
  exact (pairs.forall hb ha different).1

end Cedar.Verified.Checking.ComplexIsolation
