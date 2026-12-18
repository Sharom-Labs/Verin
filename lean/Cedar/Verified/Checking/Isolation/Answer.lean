module
public import Cedar.Verified.Checking.Isolation.Identification
import all Cedar.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.solutions cedar_checking.core.closed
open cedar_checking.core.gaussian cedar_checking.core.identity
open cedar_arithmetic.rational Polynomial
namespace Cedar.Verified.Checking.Isolation
open Returned Claim Solutions
variable {env : Environment} {run : Poly.Exec} {lits : LitTable}
open cedar_checking.core.isolation

/-- `None` is the entire list (including real-only selection, since the
proved path checks that all roots are real). Indexing uses multiplicity. -/
def select {α : Type} (i : Option ℕ) (l : List α) :=
  match i with
  | none => l
  | some j => (l.drop j).take 1

def copies (l : List Row) (m : Row → ℕ) := l.flatMap fun r => List.replicate (m r) r

theorem copies_order {l : List Row} {n : Usize} (h : Ordered env l n) (m : Row → ℕ) :
    ((copies l m).map (pick env)).Pairwise (· ≤ ·) := by
  rw [copies,List.pairwise_map,List.pairwise_flatMap]
  refine ⟨fun r _ => List.pairwise_replicate.mpr (.inr le_rfl),?_⟩
  apply (List.pairwise_map.mp h.order).imp
  intro a b lt u hu v hv
  obtain rfl := (List.mem_replicate.mp hu).2
  obtain rfl := (List.mem_replicate.mp hv).2
  exact _root_.le_of_lt lt

/-- Either the matching factor's indexed node (the ordered subsequence
exhausts that factor by `block_sound`), or a separately checked value. -/
def Represents (env : Environment) (run : Poly.Exec) (r : Row) (x : ℝ) :=
  x = pick env r ∨ Located run (realPoly env r.1) r.2 x

private theorem selections {l : List Row} {n : Usize} (h : Ordered env l n)
    (normal : ∀ r ∈ l, NormalBox r.2) {targets : List Row} {ys : List ℝ}
    (sub : targets ⊆ l) (ok : List.Forall₂ (Represents env run) targets ys) :
    ys = targets.map (pick env) := by
  induction ok with
  | nil => rfl
  | @cons r x rs xs good _ ih =>
    have hr := sub List.mem_cons_self
    have eq := good.elim id (identifies (h.one r hr) (normal r hr))
    rw [List.map_cons,eq,ih (fun _ e => sub (List.mem_cons_of_mem _ e))]

/-- End-to-end certificate statement, including the selected values. The
permutation premise is purely the decoding of factor/index pairs, repeated
according to their payload multiplicities, not a statement about roots. -/
theorem root_isolation_sound {xs : Rows} {w : Witness} {bs : List Block} {e : ClosedKind}
    {m : Row → ℕ} {i : Option ℕ} {ys : List ℝ}
    (table : Table env lits) (tree : ProductTree env lits run bs e)
    (normal : ∀ r ∈ decode xs, NormalBox r.2)
    (layout : ∀ b ∈ bs, Layout env (decode xs) b)
    (indices : (copies (decode xs) m).Perm (bs.flatMap Block.group))
    (bound : ∀ j, i = some j → j < (copies (decode xs) m).length)
    (h : cedar_checking.core.isolation.verify e w xs lits run = ok (.Ok true))
    (ok : List.Forall₂ (Represents env run) (select i (copies (decode xs) m)) ys) :
    ∃ roots : List ℝ, roots.Pairwise (· ≤ ·) ∧
      (roots.map Complex.ofReal : Multiset ℂ) = (polynomial env w.p).roots ∧
      ys = select i roots ∧ (i.isSome → ys.length = 1) := by
  obtain ⟨_,_,n,ord,_,all⟩ := verify_sound table tree normal layout h
  refine ⟨_,copies_order ord m,?_,?_⟩
  · rw [← all]
    have eq := (indices.map (pick env)).map Complex.ofReal
    rw [Multiset.coe_eq_coe]
    simpa only [values,List.map_flatMap,Function.comp_def] using eq
  · have sub : select i (copies (decode xs) m) ⊆ decode xs := by
      intro r hr
      have mem : r ∈ copies (decode xs) m := by
        cases i with
        | none => exact hr
        | some j => exact List.mem_of_mem_drop (List.mem_of_mem_take hr)
      obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp mem
      rwa [(List.mem_replicate.mp h).2]
    rw [selections ord normal sub ok]
    cases i with
    | none => simp [select]
    | some j =>
      have := bound j rfl
      simp [select,List.map_take,List.map_drop]; omega
