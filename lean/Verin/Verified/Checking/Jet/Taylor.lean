module
public import Verin.Verified.Checking.Jet.Product
public import Verin.Verified.Checking.Jet.Composition
import all Verin.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Filter Topology Asymptotics Aeneas Std Result
open verin_checking.core.jet verin_checking.core.gaussian
namespace Verin.Verified.Checking.Jet
open Returned Identity Derivative
variable {α : Type} {s : Scale α} {a b c r : Sparse} {x y : Mono} {run : Poly.Exec} {k l : Usize}

def factor (b : Bool) (n : ℕ) : ℂ := if b then -1 / n else 1 / n.factorial

theorem partial_succ (b : Bool) (n : ℕ) (x : ℂ) : partialSum b (n+1) x =
    factor b (n+1) * x^(n+1) + partialSum b n x := by
  cases b
  · simp only [partialSum,Bool.false_eq_true,ite_false,Finset.sum_range_succ _ (n+1),factor]; ring
  · simp only [partialSum,ite_true,Complex.logTaylor_succ (n+1),Pi.add_apply,factor]
    rw [neg_pow x,← mul_assoc,← pow_add,show n+1+1+(n+1) = 2*(n+1)+1 by omega,pow_succ,pow_mul]
    norm_num; ring

structure Step (s : Scale α) (b : Bool) (u : Sparse) (k n : ℕ) (t : State) : Prop where
  vp : good t.power
  vt : good t.total
  vw : Canonical t.weight
  ew : b = false → denote t.weight = 1 / n.factorial
  power : Tail s k (val s u ^ n - val s t.power)
  total : Tail s k (partialSum b n ∘ val s u - val s t.total)

abbrev scalar (c : Gaussian) : Mono := ⟨0#usize,0#usize,0#usize,c⟩
theorem term_scalar (s : Scale α) (c : Gaussian) : term s (scalar c) = fun _ => denote c := by
  funext; simp [term,weight]

private theorem start (s : Scale α) (b : Bool) (u : Sparse) (k : ℕ) :
    Step s b u k 0 ⟨.More (scalar gOne) .End,gOne,if b then .End else .More (scalar gOne) .End⟩ := by
  have v : good (.More (scalar gOne) .End) := ⟨⟨gOne_b.1.1,gOne_b.2.1⟩,trivial⟩
  have e : val s (.More (scalar gOne) .End) = 1 := by rw [val,term_scalar,gOne_v,val,add_zero]; rfl
  refine ⟨v,by cases b; exact v; trivial,v.1,by simp [gOne_v],?_,?_⟩
  · simp only [e,pow_zero,sub_self]; exact Tail.zero ..
  · suffices partialSum b 0 ∘ val s u = val s (if b then .End else .More (scalar gOne) .End) by
      rw [this,sub_self]; exact Tail.zero ..
    cases b <;> simp [e,partialSum,Complex.logTaylor,Function.comp_def,val] <;> rfl

variable {n : ℕ} {i : I64} {t : State} {log : Bool}

private theorem next_weight {p : State} (prev : Step s log a k.val n p) (ni : i.val = (↑n:ℤ)+1)
    {v w : Gaussian} (hv : Gaussian.reciprocal (coeff i) run = ok (.Ok v))
    (hw : Gaussian.multiply (if log then coeff (-1)#i64 else p.weight) v run = ok (.Ok w)) :
    Canonical w ∧ denote w = factor log (n+1) := by
  have nz : denote (coeff i) ≠ 0 := by rw [coeff_val,ni]; norm_cast
  obtain ⟨cv,ev⟩ := invOk (coeff_valid i) nz run hv
  have vc : Canonical (if log then coeff (-1)#i64 else p.weight) := by split;exact coeff_valid _;exact prev.vw
  obtain ⟨cw,ew⟩ := mulOk vc cv run hw
  refine ⟨cw,?_⟩
  rw [ew,ev,coeff_val,ni]
  cases log
  · simp [prev.ew rfl,factor,Nat.factorial_succ,mul_comm]
  · simp [factor,coeff_val,div_eq_mul_inv]

set_option maxHeartbeats 900000 in
theorem taylor_ok (s : Scale α) (va : good a) (ni : i.val = ↑n)
    (h : verin_checking.core.jet.taylor log a i k run = ok (.Ok t)) : Step s log a k.val n t := by
  induction n generalizing i t with
  | zero =>
    have z : i = 0#i64 := by scalar_tac
    rw [verin_checking.core.jet.taylor] at h
    cases log <;> simp [z,one_mk,verin_checking.core.jet.unit] at h <;> subst t <;> exact start ..
  | succ n ih =>
    have ne : i ≠ 0#i64 := by scalar_tac
    rw [verin_checking.core.jet.taylor] at h
    simp only [ne,ite_false,core.result.Result.Insts.CoreOpsTry.branch] at h
    obtain ⟨j,hj,h⟩ := splitBind h
    have nj : j.val = ↑n := by
      have sub := IScalar.sub_equiv i 1#i64; rw [hj] at sub; have := sub.2.1; simp at this; omega
    pair_return p,hp from h
    have prev := ih nj hp
    pair_return q,hq from h
    have same : Tail s k.val (val s a - val s a) := by rw [sub_self]; exact Tail.zero ..
    obtain ⟨vq,eq⟩ := multiply prev.vp va prev.power same hq
    rw [← pow_succ] at eq
    have ec : (if log then Gaussian.from_i64 (-1)#i64 else ok p.weight) =
        ok (if log then coeff (-1)#i64 else p.weight) := by cases log <;> simp [coeff_mk]
    simp only [ec,coeff_mk i,bind_ok] at h
    pair_return v,hv from h
    pair_return w,hw from h
    obtain ⟨vw,ew⟩ := next_weight prev ni hv hw
    simp only [Gaussian.Insts.CoreCloneClone.clone,ratClone,bind_ok,verin_checking.core.jet.unit] at h
    pair_return r,hr from h
    simp at h; subst t
    obtain ⟨vr,er⟩ := row_ok (x := scalar w) s vw vq prev.vt hr
    rw [term_scalar,ew] at er
    refine ⟨vq,vr,vw,fun e => by rw [ew,factor,e];rfl,eq,?_⟩
    have ep := (Tail.const s (factor log (n+1))).mul eq
    rw [Nat.zero_add] at ep
    have step : partialSum log (n+1) ∘ val s a =
        (fun _ => factor log (n+1)) * val s a ^ (n+1) + partialSum log n ∘ val s a := by
      funext x; exact partial_succ ..
    rw [step]
    convert (ep.add prev.total).add er using 1; ring
