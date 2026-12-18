module
public import Cedar.Verified.Checking.Solutions.Count
import all Cedar.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.solutions cedar_checking.core.closed
open cedar_checking.core.gaussian cedar_checking.core.identity
namespace Cedar.Verified.Checking.Solutions
open Returned Claim
variable {env : Environment} {run : Poly.Exec} {lits : LitTable} {e r : ClosedKind}

variable {w : Witness} {xs : Members} {n : Usize}

/-- Set equality, not simply a count or an inclusion. The left side
    denotes the actual member trees. On the right, evaluation is at an
    arbitrary complex input and undefined is not zero. -/
theorem solve_sound (table : Table env lits) (valid : Valid e)
    (validRoots : ∀ y ∈ entries xs, Valid y)
    (h : solve e xs w lits run = ok (.Ok (n,true))) :
    (∀ y ∈ entries xs, ∃ z, source env y = .number z) ∧
    (listed env xs : Set ℂ) = {z | sourceDenotation (atRoot env z) e = some 0} := by
  simp only [solve,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨res,hm,h⟩ := splitBind h
  pair_return k,hk from h
  cases res with
  | Err err => cases err <;> simp at h
  | Ok m =>
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨np,card,ev⟩ := count_sound table valid hk
    obtain ⟨defs,size,roots⟩ := members_sound table valid validRoots hm
    have spec (z : ℂ) : z ∈ (polynomial env w.p).roots.toFinset ↔
        sourceDenotation (atRoot env z) e = some 0 := by
      rw [ev,Multiset.mem_toFinset,Polynomial.mem_roots np,Polynomial.IsRoot,Option.some.injEq]
    have same : listed env xs = (polynomial env w.p).roots.toFinset :=
      Finset.eq_of_subset_of_card_le (fun z hz => (spec z).mpr (roots z hz)) (by omega)
    refine ⟨defs,?_⟩
    ext z
    rw [same]
    exact spec z
