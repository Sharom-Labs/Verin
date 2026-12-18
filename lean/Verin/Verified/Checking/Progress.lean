module
public import Verin.Verified.Checking.Evaluation
import all Verin.Verified.Checking.Gaussian

/-! Non-vacuity. In addition to `eval_sound` (no resource assumptions),
    these compositional success rules use the Stage 1 workspace bounds. -/
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer rational
open verin_checking.core.gaussian verin_checking.core.closed
namespace Verin.Verified.Checking
open Poly (Exec)

variable {lits : Aeneas.Std.Slice Rational} {run : Exec} {a b : ClosedKind} {n m : Nat}

def Computes (lits : Aeneas.Std.Slice Rational) (run : Exec) (e : ClosedKind) (width : Nat) :=
  eval e lits run ⦃ out => ∃ x, out = .Ok (.Number x) ∧ Bounded width x ⦄

theorem literalComputes (i : Usize) (hi : i.val < lits.val.length)
    (hn : Poly.QB n lits.val[i.val]) (pos : 1 ≤ n) : Computes lits run (.Literal i) n := by
  unfold Computes
  rw [eval]
  have lt : i < lits.len := by scalar_tac
  simp only [lt,ite_true]
  simp [Slice.index_usize,Slice.getElem?_Usize_eq,hi,ratClone,real_mk]
  exact ⟨hn,zeroQ_b pos⟩

theorem addComputes (ha : Computes lits run a n) (hb : Computes lits run b m)
    (hr : ready (some run)) (room : workspace (n+m+1)) :
    Computes lits run (.Binary .Add a b) (n+m+1) := by
  unfold Computes at *
  rw [eval]
  apply spec_bind ha
  rintro _ ⟨x,rfl,hx⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  apply spec_bind hb
  rintro _ ⟨y,rfl,hy⟩
  simp only [bind_ok,binary,verin_checking.core.closed.apply,core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (add_spec x y hx hy run hr room)
  rintro _ ⟨v,rfl,hv,_⟩
  simp [hv]

theorem multiplyComputes (ha : Computes lits run a n) (hb : Computes lits run b m)
    (hr : ready (some run)) (room : workspace (2*(n+m)+1)) :
    Computes lits run (.Binary .Multiply a b) (2*(n+m)+1) := by
  unfold Computes at *
  rw [eval]
  apply spec_bind ha
  rintro _ ⟨x,rfl,hx⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  apply spec_bind hb
  rintro _ ⟨y,rfl,hy⟩
  simp only [bind_ok,binary,verin_checking.core.closed.apply,core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (multiply_spec x y hx hy run hr room)
  rintro _ ⟨v,rfl,hv,_⟩
  simp [hv]

/-- The power dispatcher returns a domain decision, a value or an explicit
    decline, rather than failing, within the Stage 1 budgets. -/
theorem powerReturns (x y : Gaussian) (hx : Bounded n x) (hy : Bounded m y)
    (p q : I64) (hp : Integer.to_i64 y.real.numerator = ok (some p))
    (hq : Integer.to_i64 y.real.denominator = ok (some q))
    {s : Nat} (root : Option Rational) (hc : ∀ r ∈ root, Poly.QB s r)
    (hr : ready (some run)) (room : workspace (powerSize (max n (max s 1)) p))
    (rootRoom : 1 < q.val → workspace (powerWidth (max s 1) q.val.toNat)) :
    power x y root run ⦃ out => ∃ v, out = .Ok v ⦄ := by
  simp only [power,zero_test x hx,zero_test y hy,isZero _ hy.1.1,ratNeg _ hy.1.1,one_mk,zero_mk,
    real_test y hy.2.1,Rational.impl.numerator,Rational.impl.denominator,hp,hq,
    bind_ok,decide_eq_true_eq,core.result.Result.Insts.CoreOpsTry.branch]
  split
  · repeat' first | split | simp only [spec_ok]; exact ⟨_,rfl⟩
  split
  case isFalse => simp
  cases root <;> simp only [ratClone,bind_ok]
  all_goals
    apply spec_bind (power_spec x hx p q _ hc run hr room rootRoom)
    intro out hout
    cases out with
    | Err => exact False.elim hout
    | Ok w => cases w <;> simp
