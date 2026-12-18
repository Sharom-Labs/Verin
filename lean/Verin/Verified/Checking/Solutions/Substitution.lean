module
public import Verin.Verified.Checking.Claim.Identity
import all Verin.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.solutions verin_checking.core.closed
open verin_checking.core.gaussian verin_checking.core.identity
namespace Verin.Verified.Checking.Solutions
open Returned Claim
variable {env : Environment} {run : Poly.Exec} {lits : LitTable} {e r : ClosedKind}

private theorem copy_ok (op : Op) : verin_checking.core.solutions.copy op = ok op := by
  cases op with
  | Power p => cases p <;> simp [verin_checking.core.solutions.copy,ratClone]
  | Compare r _ => cases r <;> rfl
  | _ => rfl

abbrev Values := Aeneas.Std.Slice ClosedKind
variable {v : Values}
private theorem unchanged (v : Values) (e : ClosedKind) : rebuild e v false = ok e := by
  induction e <;> rw [rebuild] <;> simp_all [copy_ok,verin_checking.core.solutions.binary]

def substTree (v : Values) : ClosedKind → ClosedKind
  | .Atom i => v.val[i.val]?.getD (.Atom i)
  | .Binary op a b => .Binary op (substTree v a) (substTree v b)
  | .Select c a b => .Select (substTree v c) (substTree v a) (substTree v b)
  | x => x

theorem substitute_ok (e : ClosedKind) (v : Values) : substitute e v = ok (substTree v e) := by
  unfold substitute
  induction e with
  | Atom i =>
    rw [rebuild,substTree]
    by_cases h : i.val < v.val.length
    · simp [Slice.index_usize,Slice.getElem?_Usize_eq,h,unchanged]
    · simp [h]
  | _ => rw [rebuild] ; simp_all [copy_ok,verin_checking.core.solutions.binary,substTree]

theorem valid_subst (he : Valid e) (hv : ∀ y ∈ v.val, Valid y) : Valid (substTree v e) := by
  induction e with
  | Atom i =>
    rw [substTree]
    cases h : v.val[i.val]? with
    | some y => exact hv y (List.mem_of_getElem? h)
    | none => trivial
  | _ => simp_all [substTree,Valid]

/-- Only the original expression is traversed. In particular the slots
    occurring in the replacements are interpreted in the old environment. -/
def assign (env : Environment) (v : Values) : Environment :=
  {env with atom := fun i => match v.val[i.val]? with
    | some y => sourceDenotation env y
    | none => env.atom i}

theorem substitute_sound (h : substitute e v = ok r)
    (values : ∀ y ∈ v.val, ∃ x, source env y = .number x) :
    source env r = source (assign env v) e := by
  rw [substitute_ok] at h; simp at h; subst r
  induction e with
  | Atom i =>
    rw [substTree]
    cases h : v.val[i.val]? with
    | some y =>
      obtain ⟨x,hx⟩ := values y (List.mem_of_getElem? h)
      simp [source,assign,h,sourceDenotation,hx,numeric]
    | none => simp [source,assign,h]
  | _ => simp_all [substTree,source,assign]
