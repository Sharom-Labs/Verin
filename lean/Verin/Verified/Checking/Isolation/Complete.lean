module
public import Verin.Verified.Checking.Isolation.Order
import all Verin.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.solutions verin_checking.core.closed
open verin_checking.core.gaussian verin_checking.core.identity
open verin_arithmetic.rational Polynomial
namespace Verin.Verified.Checking.Isolation
open Returned Claim Solutions
variable {env : Environment} {run : Poly.Exec} {lits : LitTable}
open verin_checking.core.isolation

/-- The adapter repeats a block once per unit of multiplicity. `group`
is its subsequence of the global order (local indices must increase).
Coefficients may be in distinct literal slots. -/
structure Block where
  factor : ℂ[X]
  group : List Row

def values (env : Environment) (l : List Row) : List ℂ :=
  (l.map (pick env)).map Complex.ofReal

structure Layout (env : Environment) (l : List Row) (b : Block) : Prop where
  sub : b.group.Sublist l
  matching : ∀ r ∈ b.group, polynomial env r.1 = b.factor
  size : b.factor.natDegree = b.group.length

/-- Syntactic binding of the multiply tree, including its checked
Horner calls. This is not a hypothesis asserting the factorization. -/
inductive ProductTree (env : Environment) (lits : LitTable) (run : Poly.Exec) :
    List Block → ClosedKind → Prop
  | one {i} (literal : env.literal i = 1) : ProductTree env lits run [] (.Literal i)
  | mul {b bs e p o} (pack : polynomial env p = b.factor)
      (read : horner p true lits run = ok (.Ok o)) (rest : ProductTree env lits run bs e) :
      ProductTree env lits run (b :: bs) (.Binary .Multiply o.tree e)

theorem tree_sound {bs : List Block} {e : ClosedKind} (table : Table env lits)
    (tree : ProductTree env lits run bs e) :
    Valid e ∧ ∀ z : ℂ, source (atRoot env z) e = .number ((bs.map Block.factor).prod.eval z) := by
  induction tree with
  | one lit => exact ⟨trivial,by simp [source,atRoot,lit]⟩
  | mul pack read _ ih =>
    have spec := horner_sound table read
    refine ⟨⟨trivial,spec.valid,ih.1⟩,?_⟩
    intro z; simp [source,(spec.values z).2.2,ih.2 z,Checking.combine,interpret,pack]

variable {l : List Row} {n : Usize} {b : Block}

theorem block_sound (ordered : Ordered env l n) (layout : Layout env l b)
    (hb : b.factor ≠ 0) : (values env b.group : Multiset ℂ) = b.factor.roots := by
  have unique := ordered.order.sublist (layout.sub.map (pick env))
  have nd := unique.nodup.map Complex.ofReal_injective
  have le : (values env b.group : Multiset ℂ) ≤ b.factor.roots := by
    rw [Multiset.le_iff_subset (by simpa [values] using nd)]
    intro z hz
    change z ∈ values env b.group at hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    apply (mem_roots hb).mpr
    rw [IsRoot.def,← layout.matching r hr,← complexify,lift_eval,
      (picked (ordered.one r (layout.sub.subset hr))).2,Complex.ofReal_zero]
  exact Multiset.eq_of_le_of_card_le le (by simpa [values,layout.size] using card_roots' b.factor)

theorem repeated_sound {bs : List Block} (ordered : Ordered env l n)
    (layout : ∀ b ∈ bs, Layout env l b) (ne : (bs.map Block.factor).prod ≠ 0) :
    (bs.flatMap (fun b => values env b.group) : Multiset ℂ) = (bs.map Block.factor).prod.roots := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons,List.prod_cons] at ne
    rw [List.map_cons,List.prod_cons,roots_mul ne,List.flatMap_cons,← Multiset.coe_add,
      block_sound ordered (layout b (by simp)) (left_ne_zero_of_mul ne),
      ih (fun d hd => layout d (by simp [hd])) (right_ne_zero_of_mul ne)]

/-- One root in every box, ordered and exhaustive (cardinality from the
Bézout proof), and *all multiplicities* from the checked product. -/
theorem verify_sound {xs : Rows} {w : Witness} {bs : List Block} {e : ClosedKind}
    (table : Table env lits) (tree : ProductTree env lits run bs e)
    (normal : ∀ r ∈ decode xs, NormalBox r.2)
    (layout : ∀ b ∈ bs, Layout env (decode xs) b)
    (h : verin_checking.core.isolation.verify e w xs lits run = ok (.Ok true)) :
    let p := polynomial env w.p
    p ≠ 0 ∧ p = (bs.map Block.factor).prod ∧
    ∃ k : Usize, Ordered env (decode xs) k ∧ p.roots.toFinset.card = k.val ∧
      (bs.flatMap (fun b => values env b.group) : Multiset ℂ) = p.roots := by
  simp only [verin_checking.core.isolation.verify,core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return n,hn from h
  pair_return m,hm from h
  simp at h; subst m
  obtain ⟨valid,ev⟩ := tree_sound table tree
  obtain ⟨np,card,eq⟩ := count_sound table valid hn
  have ord := rows_sound table normal hm
  have fact : polynomial env w.p = (bs.map Block.factor).prod := by
    apply Polynomial.funext; intro z
    have hz := eq z
    rw [sourceDenotation,ev,numeric,Option.some.injEq] at hz
    exact hz.symm
  refine ⟨np,fact,n,ord,card,?_⟩
  rw [fact]; exact repeated_sound ord layout (fact ▸ np)
