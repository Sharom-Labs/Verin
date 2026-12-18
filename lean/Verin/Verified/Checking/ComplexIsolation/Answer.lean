module
public import Verin.Verified.Checking.ComplexIsolation.Order
public import Verin.Verified.Checking.Isolation.Answer

@[expose] public noncomputable section
open Aeneas Std Result Polynomial
open verin_checking.core.solutions verin_checking.core.closed
namespace Verin.Verified.Checking.ComplexIsolation
open Isolation Returned Claim Solutions
variable {env : Environment} {run : Poly.Exec} {lits : LitTable}

/-- The adapter expands multiplicities by repeating the same factor block.
Each block is independently exhaustive, so multiplying the checked factors
also multiplies the roots with exactly the advertised multiplicities. -/
theorem product_roots {bs : List Block} {cells : Block → List Cell}
    (covers : ∀ b ∈ bs, Cover b.factor (cells b))
    (ne : (bs.map Block.factor).prod ≠ 0) :
    (bs.flatMap (fun b => (cells b).map (picked b.factor)) : Multiset ℂ) =
      (bs.map Block.factor).prod.roots := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons,List.prod_cons] at ne
    rw [List.flatMap_cons,← Multiset.coe_add,List.map_cons,List.prod_cons,roots_mul ne,
      (cover_sound (left_ne_zero_of_mul ne) (covers b (by simp))).2,
      ih (fun b hb => covers b (List.mem_cons_of_mem _ hb)) (right_ne_zero_of_mul ne)]

/-- `rows` decodes the distinct factor/index pairs. `expanded` repeats
those pairs as specified by the multiplicities. The permutation merely
matches that bookkeeping to the repeated blocks of the product tree. -/
theorem root_multiset_sound {bs : List Block} {cells : Block → List Cell}
    {e : ClosedKind} {w : Witness} {n : Usize}
    {rows expanded : List (Block × Cell)}
    (table : Table env lits) (tree : ProductTree env lits run bs e)
    (covers : ∀ b ∈ bs, Cover b.factor (cells b))
    (index : expanded.Perm (bs.flatMap (fun b => (cells b).map (b, ·))))
    (same : ∀ r, r ∈ rows ↔ r ∈ expanded)
    (size : rows.length = n.val)
    (counted : count e w lits run = ok (.Ok n)) :
    let p := polynomial env w.p
    let value := fun r : Block × Cell => picked r.1.factor r.2
    (expanded.map value : Multiset ℂ) = p.roots ∧ (rows.map value).Nodup := by
  dsimp only
  obtain ⟨valid,ev⟩ := tree_sound table tree
  obtain ⟨ne,card,eq⟩ := count_sound table valid counted
  have prod : polynomial env w.p = (bs.map Block.factor).prod := by
    apply Polynomial.funext
    intro z
    simpa [sourceDenotation,ev z,numeric] using (eq z).symm
  have all : (expanded.map (fun r : Block × Cell => picked r.1.factor r.2) : Multiset ℂ) =
      (polynomial env w.p).roots := by
    rw [prod,← product_roots covers (prod ▸ ne), Multiset.coe_eq_coe]
    simpa [List.map_flatMap,Function.comp_def] using index.map (fun r : Block × Cell => picked r.1.factor r.2)
  refine ⟨all,?_⟩
  classical
  apply List.nodup_iff_le_length_dedup.mpr
  rw [List.length_map,size,← card,← List.card_toFinset]
  apply Finset.card_le_card
  intro z hz
  have hm : z ∈ expanded.map (fun r : Block × Cell => picked r.1.factor r.2) := by
    change z ∈ (expanded.map (fun r : Block × Cell => picked r.1.factor r.2) : Multiset ℂ)
    rw [all]
    exact Multiset.mem_toFinset.mp hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,(same r).mpr hr,rfl⟩)

/-- Knowing both a value's exact residual and its enclosure identifies the
root. The enclosure alone is not an equality test. -/
theorem identifies {p : ℂ[X]} {cells : List Cell} {c : Cell} {y : ℂ}
    (ne : p ≠ 0) (cover : Cover p cells) (inList : c ∈ cells)
    (apart : ∀ d ∈ cells, d ≠ c → Disjoint d.inner c.region)
    (bound : y ∈ c.region) (zero : p.IsRoot y) : y = picked p c := by
  have h := (original_complex_singleton ne cover inList apart).1
  have known := picked_spec cover inList
  exact h.unique ⟨bound,zero⟩ ⟨c.subset known.1,known.2⟩

inductive Selection where
  | all
  | real
  | index (i : ℕ)

open Classical in
def selectValues (s : Selection) (roots : List ℂ) : List ℂ :=
  match s with
  | .all => roots
  | .real => roots.filter (fun z => decide (z.im = 0))
  | .index i => (roots.drop i).take 1

abbrev Entry := Block × Cell

def value (r : Entry) : ℂ := picked r.1.factor r.2

def Represents (r : Entry) (y : ℂ) : Prop :=
  y = value r ∨ (y ∈ r.2.region ∧ r.1.factor.IsRoot y ∧
    ∃! z, z ∈ r.2.region ∧ r.1.factor.IsRoot z)

open Classical in
def selectEntries (s : Selection) (rows : List Entry) : List Entry :=
  match s with
  | .all => rows
  | .real => rows.filter (fun r => decide ((value r).im = 0))
  | .index i => (rows.drop i).take 1

private theorem selected_subset (s : Selection) (rows : List Entry) : selectEntries s rows ⊆ rows := by
  intro r h
  cases s with
  | all => exact h
  | real => exact List.mem_of_mem_filter h
  | index => exact List.mem_of_mem_drop (List.mem_of_mem_take h)

private theorem selected_map (s : Selection) (rows : List Entry) :
    (selectEntries s rows).map value = selectValues s (rows.map value) := by
  cases s <;> simp [selectEntries, selectValues, List.filter_map, Function.comp_def]

private theorem represented {rows : List Entry} {ys : List ℂ}
    (valid : ∀ r ∈ rows, value r ∈ r.2.region ∧ r.1.factor.IsRoot (value r))
    (answer : List.Forall₂ Represents rows ys) : ys = rows.map value := by
  induction answer with
  | nil => rfl
  | @cons r y rs ys h _ ih =>
    have equality := h.elim id fun near => near.2.2.unique ⟨near.1,near.2.1⟩
      (valid r List.mem_cons_self)
    rw [List.map_cons,equality,ih (fun a ha => valid a (List.mem_cons_of_mem _ ha))]

/-- Binding the output requires either the indexed defining factor or
exact equality to the picked root. `Forall₂` also checks the output's
length, including the singleton requirement for an index. -/
theorem root_isolation_sound {bs : List Block} {cells : Block → List Cell}
    {e : ClosedKind} {w : Witness} {n : Usize}
    {rows : List (Block × Cell)} {m : Block × Cell → ℕ} {s : Selection} {ys : List ℂ}
    (table : Table env lits) (tree : ProductTree env lits run bs e)
    (covers : ∀ b ∈ bs, Cover b.factor (cells b))
    (index : (rows.flatMap fun r => List.replicate (m r) r).Perm
      (bs.flatMap (fun b => (cells b).map (b, ·))))
    (positive : ∀ r ∈ rows, 0 < m r) (size : rows.length = n.val)
    (counted : count e w lits run = ok (.Ok n))
    (ordered : (rows.map fun r => picked r.1.factor r.2).IsChain Before)
    (bound : ∀ i, s = .index i → i < (rows.flatMap fun r => List.replicate (m r) r).length)
    (result : List.Forall₂ Represents (selectEntries s (rows.flatMap fun r => List.replicate (m r) r)) ys) :
    ∃ roots : List ℂ, roots.Pairwise (fun x y => x = y ∨ Before x y) ∧
      (roots : Multiset ℂ) = (polynomial env w.p).roots ∧ ys = selectValues s roots ∧
      (∀ i, s = .index i → ys.length = 1) := by
  have mem (r : Block × Cell) : r ∈ rows ↔ r ∈ rows.flatMap (fun a => List.replicate (m a) a) := by
    constructor
    · intro h
      exact List.mem_flatMap.mpr ⟨r,h,List.mem_replicate.mpr ⟨(positive r h).ne',rfl⟩⟩
    · intro h
      obtain ⟨a,ha,hr⟩ := List.mem_flatMap.mp h
      rwa [(List.mem_replicate.mp hr).2]
  obtain ⟨all,_⟩ := root_multiset_sound table tree covers index mem size counted
  have answer : ys = selectValues s ((rows.flatMap fun r => List.replicate (m r) r).map value) := by
    rw [← selected_map]
    apply represented (answer := result)
    intro r hr
    have hm := index.mem_iff.mp (selected_subset s _ hr)
    obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp hm
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
    have spec := picked_spec (covers b hb) hc
    exact ⟨c.subset spec.1,spec.2⟩
  refine ⟨_,?_,all,answer,?_⟩
  · rw [List.pairwise_map,List.pairwise_flatMap]
    refine ⟨fun r _ => List.pairwise_replicate.mpr (.inr (.inl rfl)),?_⟩
    apply (List.pairwise_map.mp ordered.pairwise).imp
    intro a b lt x hx y hy
    rw [(List.mem_replicate.mp hx).2,(List.mem_replicate.mp hy).2]
    exact .inr lt
  · intro i h
    rw [answer,h,selectValues,List.length_take,List.length_drop,List.length_map]
    have := bound i h
    omega

/-- Indexed nodes denote the root at an index of the checked ordered
factor, not an approximate value at the center of its box. -/
theorem indexed_sound {p : ℂ[X]} {cells : List Cell} {i : ℕ} {c : Cell}
    (hp : p ≠ 0) (cover : Cover p cells) (atIndex : cells[i]? = some c)
    (adjacent : (cells.map (picked p)).IsChain Before) :
    ∃ roots : List ℂ, (roots : Multiset ℂ) = p.roots ∧ roots.Pairwise Before ∧
      roots[i]? = some (picked p c) := by
  refine ⟨_,(cover_sound hp cover).2,adjacent.pairwise,?_⟩
  simp [List.getElem?_map,atIndex]

/-- A finite set of indexed nodes from one checked layout proves the
complex solution set when the extracted count binds that layout's
polynomial to the input residual (including definedness). -/
theorem indexed_solution_sound {e : ClosedKind} {w : Witness} {n : Usize}
    {cells : List Cell} {ys : List ℂ}
    (table : Table env lits) (valid : Valid e)
    (counted : count e w lits run = ok (.Ok n))
    (cover : Cover (polynomial env w.p) cells)
    (indices : ys.Perm (cells.map (picked (polynomial env w.p)))) :
    {z | z ∈ ys} = {z | sourceDenotation (atRoot env z) e = some 0} := by
  classical
  obtain ⟨hp,_,ev⟩ := count_sound table valid counted
  have perm := Multiset.coe_eq_coe.mpr indices
  rw [(cover_sound hp cover).2] at perm
  ext z
  change z ∈ ys ↔ sourceDenotation (atRoot env z) e = some 0
  rw [ev,Option.some.injEq,← IsRoot.def,← mem_roots hp,← perm]
  rfl

end Verin.Verified.Checking.ComplexIsolation
