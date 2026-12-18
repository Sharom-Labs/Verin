module
public import Verin.Verified.Checking.Solutions.Substitution
public import Verin.Verified.Checking.Elimination
import all Verin.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.solutions verin_checking.core.closed
open verin_checking.core.gaussian verin_checking.core.identity
namespace Verin.Verified.Checking.Solutions
open Returned Claim
variable {env : Environment} {run : Poly.Exec} {lits : LitTable} {e r : ClosedKind}

variable {xs : Members} {x : Gaussian} {n : Usize}

def entries : Members → List ClosedKind
  | .End => []
  | .Next y tail => y :: entries tail

def listed (env : Environment) (xs : Members) :=
  ((entries xs).filterMap (sourceDenotation env)).toFinset

def atRoot (env : Environment) (z : ℂ) : Environment :=
  {env with atom := fun i => if i.val = 0 then some z else env.atom i}

theorem number_ok (table : Table env lits) (he : Valid e)
    (h : number e lits run = ok (.Ok x)) : Canonical x ∧ source env e = .number (denote x) := by
  simp only [number,core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return y,hy from h
  cases y <;> simp at h
  subst x; exact eval_sound table run e he hy

theorem distinct_ok (table : Table env lits) (hx : Canonical x)
    (valid : ∀ y ∈ entries xs, Valid y) (h : distinct x xs lits run = ok (.Ok true)) :
    denote x ∉ listed env xs := by
  induction xs with
  | End => simp [listed,entries]
  | Next y tail ih =>
    rw [distinct] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    pair_return a,ha from h
    pair_return d,hd from h
    obtain ⟨na,ea⟩ := number_ok table (valid y (by simp [entries])) ha
    unfold Gaussian.subtract at hd
    obtain ⟨b,hb,hd⟩ := splitBind hd
    obtain ⟨nb,eb⟩ := Dense.negEntry (v := denote a) ⟨na,rfl⟩ hb
    obtain ⟨nd,ed⟩ := addOk hx nb run hd
    rw [zeroEq d nd,bind_ok] at h
    split at h
    · simp at h
    rename_i ne
    have diff : denote x ≠ denote a := by simpa [ed,eb,← sub_eq_add_neg,sub_eq_zero] using ne
    have rest := ih (fun y hy => valid y (by simp [entries,hy])) h
    simp [listed,entries,sourceDenotation,ea,numeric,diff] at rest ⊢
    exact rest

theorem members_sound (table : Table env lits) (he : Valid e)
    (valid : ∀ y ∈ entries xs, Valid y) (h : members e xs lits run = ok (.Ok n)) :
    (∀ y ∈ entries xs, ∃ z, source env y = .number z) ∧ (listed env xs).card = n.val ∧
    ∀ z ∈ listed env xs, sourceDenotation (atRoot env z) e = some 0 := by
  induction xs generalizing n with
  | End => rw [members] at h; simp at h; subst n; simp [entries,listed]
  | Next y tail ih =>
    rw [members] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    pair_return a,ha from h
    obtain ⟨v,hv,h⟩ := splitBind h
    obtain ⟨r,hr,h⟩ := splitBind h
    pair_return b,hb from h
    have ev : v.val = [y] := by simp [verin_polynomials.core.slice.raw.from_ref] at hv; subst v; simp
    have vy := valid y (by simp [entries])
    obtain ⟨na,ea⟩ := number_ok table vy ha
    have vr : Valid r := by
      rw [substitute_ok] at hr; simp at hr; subst r
      exact valid_subst he (by simpa [ev] using vy)
    obtain ⟨nb,eb⟩ := number_ok table vr hb
    rw [zeroEq b nb,bind_ok] at h
    split at h
    case isFalse => simp at h
    rename_i zero
    simp at zero
    pair_return okd,hd from h
    cases okd <;> simp at h
    pair_return m,hm from h
    obtain ⟨k,hk,h⟩ := splitBind h
    simp at h; subst n
    have vt : ∀ u ∈ entries tail, Valid u := fun u hu => valid u (by simp [entries,hu])
    obtain ⟨defs,card,roots⟩ := ih vt hm
    have ne := distinct_ok table na vt hd
    have eq : listed env (.Next y tail) = insert (denote a) (listed env tail) := by
      simp [listed,entries,sourceDenotation,ea,numeric]
    rw [eq,Finset.card_insert_of_notMem ne,card,Dense.plus hk]
    refine ⟨by simpa [entries,ea] using defs,by simp [add_comm],?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have es : assign env v = atRoot env (denote a) := by
        unfold assign atRoot
        congr 1; funext i
        by_cases h0 : i.val = 0
        · simp [ev,h0,sourceDenotation,ea,numeric]
        · simp [ev,h0]
      rw [← es,sourceDenotation,← substitute_sound hr (by simp [ev,ea]),eb,zero,numeric]
    exact roots z hz
