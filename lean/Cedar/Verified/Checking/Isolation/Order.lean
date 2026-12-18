module
import all Aeneas.Std.Core.Cmp
public import Cedar.Verified.Checking.Isolation.Sturm
import all Cedar.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.solutions cedar_checking.core.closed
open cedar_checking.core.gaussian cedar_checking.core.identity
open cedar_arithmetic.rational Polynomial
namespace Cedar.Verified.Checking.Isolation
open Returned Claim Solutions
variable {env : Environment} {run : Poly.Exec} {lits : LitTable}
open cedar_checking.core.isolation

variable {a b : Box} {x y : ℝ}

/-- At a touching edge strict exclusion is needed on just one side.
Two degenerate boxes at the same number never pass. -/
theorem separated_sound (na : NormalBox a) (nb : NormalBox b)
    (h : separated a b run = ok (.Ok true)) (hx : Strict a x) (hy : Strict b y) : x < y := by
  simp only [separated,core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return lt,hl from h
  cases lt with
  | true => exact _root_.lt_of_le_of_lt hx.1.2 (((less_sound na.2 nb.1 hl).mp rfl).trans_le hy.1.1)
  | false =>
    simp only [Bool.false_eq_true,ite_false,core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default] at h
    obtain ⟨eq,he,h⟩ := splitBind h
    cases eq <;> simp at h
    obtain ⟨b',hb,he⟩ := splitBind he
    cases b' <;> simp at he
    have same : val a.hi = val b.lo := by
      unfold val; exact_mod_cast (post (rational_eq_spec _ _ na.2 nb.1) hb).mp rfl
    pair_return openLeft,ho from h
    cases openLeft with
    | true => exact ((hx.2 ((less_sound na.1 na.2 ho).mp rfl)).2).trans_le (same ▸ hy.1.1)
    | false =>
      simp at h
      exact _root_.lt_of_le_of_lt (hx.1.2.trans same.le) (hy.2 ((less_sound nb.1 nb.2 h).mp rfl)).1

abbrev Row := Coeffs × Box

def decode : Rows → List Row
  | .End => []
  | .More p _ a t => (p,a) :: decode t

open Classical in
def pick (env : Environment) (r : Row) : ℝ :=
  if h : Singleton (realPoly env r.1) r.2 then h.unique.exists.choose else 0

theorem picked {r : Row} (h : Singleton (realPoly env r.1) r.2) :
    Strict r.2 (pick env r) ∧ (realPoly env r.1).eval (pick env r) = 0 := by
  rw [pick,dite_eq_left h]
  obtain ⟨hx,hz⟩ := h.unique.exists.choose_spec
  exact ⟨h.strict _ hx hz,hz⟩

structure Ordered (env : Environment) (l : List Row) (n : Usize) : Prop where
  one : ∀ r ∈ l, Singleton (realPoly env r.1) r.2
  order : (l.map (pick env)).Pairwise (· < ·)
  size : l.length = n.val

set_option maxHeartbeats 1100000 in
theorem rows_sound {xs : Rows} {n : Usize} (table : Table env lits)
    (normal : ∀ r ∈ decode xs, NormalBox r.2)
    (h : cedar_checking.core.isolation.rows xs lits run = ok (.Ok n)) : Ordered env (decode xs) n := by
  induction xs generalizing n with
  | End => rw [cedar_checking.core.isolation.rows.eq_def] at h; simp at h; subst n; constructor <;> simp [decode]
  | More p c a t ih =>
    rw [cedar_checking.core.isolation.rows.eq_def] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    pair_return ok,ho from h
    cases ok <;> simp only [ite_true,ite_false,Bool.false_eq_true] at h
    · simp at h
    rw [decode] at normal ⊢
    have na := normal _ List.mem_cons_self
    have ha := isolate_sound table na ho
    have nt : ∀ r ∈ decode t, NormalBox r.2 := fun r hr => normal r (List.mem_cons_of_mem _ hr)
    cases t with
    | End =>
      simp only at h
      pair_return m,hm from h
      obtain ⟨k,hk,h⟩ := splitBind h
      simp at h; subst n
      have rest := ih nt hm
      refine ⟨by simpa [decode] using ha,by simp [decode],?_⟩
      rw [List.length_cons,rest.size,Dense.plus hk]; simp [add_comm]
    | More q d b t =>
      simp only at h
      pair_return sep,hs from h
      cases sep <;> simp only [ite_true,ite_false,Bool.false_eq_true] at h
      · simp at h
      pair_return m,hm from h
      obtain ⟨k,hk,h⟩ := splitBind h
      simp at h; subst n
      have rest := ih nt hm
      refine ⟨?_,?_,?_⟩
      · intro r hr; rcases List.mem_cons.mp hr with rfl|hr
        · exact ha
        · exact rest.one _ hr
      · rw [List.map_cons,decode,List.map_cons]
        apply List.Pairwise.cons_cons_of_trans _ rest.order
        exact separated_sound na (nt (q,b) (by simp [decode])) hs
          (picked (r := (p,a)) ha).1 (picked (rest.one (q,b) (by simp [decode]))).1
      · rw [List.length_cons,rest.size,Dense.plus hk]; simp [add_comm]
