module
public import Verin.Verified.Checking.ComplexIsolation.Rectangle
public import Verin.Verified.Checking.Isolation.Ties

@[expose] public noncomputable section
open Aeneas Std Result Polynomial
open verin_checking.core.solutions verin_checking.core.closed
namespace Verin.Verified.Checking.ComplexIsolation
open Isolation Returned

/-- A region in the payload and the smaller region actually used for its
root: an open rectangle, a strict Sturm interval, or an exact point. -/
structure Cell where
  region : Set ℂ
  inner : Set ℂ
  subset : inner ⊆ region

def rectangleCell (a : verin_checking.core.isolation.complex.Rectangle) : Cell :=
  ⟨Region a, Interior a, interior_subset a⟩

def realCell (a : Box) : Cell :=
  ⟨{z | z.im = 0 ∧ In a z.re}, {z | z.im = 0 ∧ Strict a z.re}, fun _ h => ⟨h.1,h.2.1⟩⟩

theorem real_cell_root {p : ℝ[X]} {a : Box} (h : Isolation.Singleton p a) :
    ∃ z ∈ (realCell a).inner, (p.map Complex.ofRealHom).IsRoot z := by
  obtain ⟨x,⟨hx,hr⟩,_⟩ := h.unique
  refine ⟨x,⟨Complex.ofReal_im _, h.strict x hx hr⟩,?_⟩
  exact (lift_eval p x).trans (by rw [hr,Complex.ofReal_zero])

theorem rect_cell_root {p : ℂ[X]} {a : verin_checking.core.isolation.complex.Rectangle}
    (h : Singleton p a) : ∃ z ∈ (rectangleCell a).inner, p.IsRoot z := by
  obtain ⟨x,⟨hx,hr⟩,_⟩ := h.unique
  exact ⟨x,h.strict x hx hr,hr⟩

theorem real_cell_unique {p : ℝ[X]} {a : Box} (h : Isolation.Singleton p a) :
    ∀ z ∈ (realCell a).region, (p.map Complex.ofRealHom).IsRoot z → z ∈ (realCell a).inner := by
  intro z hz hr
  have eq : (z.re : ℂ) = z := Complex.ext rfl (by simpa using hz.1.symm)
  have r : p.eval z.re = 0 := by
    apply Complex.ofReal_injective
    simpa [← lift_eval,eq] using hr
  exact ⟨hz.1,h.strict z.re hz.2 r⟩

/-- Rectangles may touch. The tested root is strictly inside its own
rectangle, so it cannot lie even on the closed region of the other. -/
theorem rect_apart {a b : verin_checking.core.isolation.complex.Rectangle}
    (h : val a.re.hi ≤ val b.re.lo ∨ val b.re.hi ≤ val a.re.lo ∨
      val a.im.hi ≤ val b.im.lo ∨ val b.im.hi ≤ val a.im.lo) :
    Disjoint (Interior a) (Region b) ∧ Disjoint (Interior b) (Region a) := by
  rcases h with h|h|h|h <;> constructor <;>
    rw [Set.disjoint_left] <;> intro z za zb <;>
    change (_ ∧ _) at za zb
  · exact (za.1.2.trans_le (h.trans zb.1.1)).false
  · exact (za.1.1.trans_le (zb.1.2.trans h)).false
  · exact (za.1.1.trans_le (zb.1.2.trans h)).false
  · exact (za.1.2.trans_le (h.trans zb.1.1)).false
  · exact (za.2.2.trans_le (h.trans zb.2.1)).false
  · exact (za.2.1.trans_le (zb.2.2.trans h)).false
  · exact (za.2.1.trans_le (zb.2.2.trans h)).false
  · exact (za.2.2.trans_le (h.trans zb.2.1)).false

theorem mixed_apart {a : Box} {b : verin_checking.core.isolation.complex.Rectangle}
    (h : val b.im.hi < 0 ∨ 0 < val b.im.lo) :
    Disjoint (realCell a).region (Region b) := by
  rw [Set.disjoint_left]; intro z za zb
  cases h with
  | inl h => exact h.not_ge (za.1 ▸ zb.2.2)
  | inr h => exact h.not_ge (za.1 ▸ zb.2.1)

/-- Each slot supplies a root in its inner region. Geometric separation
makes those roots distinct. Degree gives exhaustion and simplicity; no
assumption about the box-search or winding algorithm is needed. -/
structure Cover (p : ℂ[X]) (cells : List Cell) : Prop where
  existsRoot : ∀ c ∈ cells, ∃ z ∈ c.inner, p.IsRoot z
  distinct : cells.Pairwise (fun a b => Disjoint a.inner b.inner)
  size : cells.length = p.natDegree

open Classical in
def picked (p : ℂ[X]) (c : Cell) : ℂ :=
  if h : ∃ z ∈ c.inner, p.IsRoot z then Classical.choose h else 0

theorem picked_spec {p : ℂ[X]} {cells : List Cell} (h : Cover p cells) {c : Cell} (hc : c ∈ cells) :
    picked p c ∈ c.inner ∧ p.IsRoot (picked p c) := by
  rw [picked, dite_eq_left (h.existsRoot c hc)]
  exact Classical.choose_spec (h.existsRoot c hc)

theorem cover_sound {p : ℂ[X]} {cells : List Cell} (hp : p ≠ 0) (h : Cover p cells) :
    (cells.map (picked p)).Nodup ∧ (cells.map (picked p) : Multiset ℂ) = p.roots := by
  have nd : (cells.map (picked p)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply (List.pairwise_iff_getElem.mpr ?_)
    intro i j hi hj ij e
    have apart := List.pairwise_iff_getElem.mp h.distinct i j hi hj ij
    exact (Set.disjoint_left.mp apart) (picked_spec h (List.getElem_mem hi)).1
      (e ▸ (picked_spec h (List.getElem_mem hj)).1)
  refine ⟨nd,Multiset.eq_of_le_of_card_le ?_ ?_⟩
  · rw [Multiset.le_iff_subset (show (cells.map (picked p) : Multiset ℂ).Nodup from by simpa using nd)]
    intro z hz
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (by simpa using hz)
    exact (mem_roots hp).mpr (picked_spec h hc).2
  · simp [card_roots',h.size]

theorem original_complex_singleton {p : ℂ[X]} {cells : List Cell} {c : Cell}
    (hp : p ≠ 0) (h : Cover p cells) (hc : c ∈ cells)
    (beside : ∀ d ∈ cells, d ≠ c → Disjoint d.inner c.region) :
    (∃! z, z ∈ c.region ∧ p.IsRoot z) ∧ p.roots.count (picked p c) = 1 := by
  classical
  have ⟨nd,all⟩ := cover_sound hp h
  have z := picked_spec h hc
  refine ⟨⟨_,⟨c.subset z.1,z.2⟩,?_⟩,?_⟩
  · intro y hy
    have mem : y ∈ cells.map (picked p) := by
      change y ∈ (cells.map (picked p) : Multiset ℂ)
      rw [all]; exact (mem_roots hp).mpr hy.2
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
    by_cases e : d = c
    · rw [e]
    exact (Set.disjoint_left.mp (beside d hd e) (picked_spec h hd).1 hy.1).elim
  · rw [← all]
    exact Multiset.count_eq_one_of_mem (by simpa using nd) (by simpa using (List.mem_map.mpr ⟨c,hc,rfl⟩ : picked p c ∈ cells.map (picked p)))

end Verin.Verified.Checking.ComplexIsolation
