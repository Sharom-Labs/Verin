module
public import Verin.Verified.Checking.Jet.Order
public import Verin.Verified.Checking.Derivative.Calculus

@[expose] public noncomputable section
open Filter Topology Asymptotics
namespace Verin.Verified.Checking.Jet
open Derivative
open Aeneas Std verin_checking.core.derivative

/-- The two outer functions used by the sparse evaluator. Circular
    functions reduce to exponentials before composition. -/
def outer (b : Bool) (x : ℂ) := if b then Complex.log (1-x) else Complex.exp x

private theorem expSlope (x : ℂ) : HasDerivAt Complex.exp (Complex.exp x) x := by
  have d := analytic (ρ := fun _ => x) (e := .Chain .Exp 0#usize (.Symbol 1#usize))
    (by trivial) (by trivial)
  simpa [eval,tangent,applyWave,waveSlope,Euler.basis,vary] using! d

private theorem logSlope (x : ℂ) (hx : x ∈ Complex.slitPlane) :
    HasDerivAt Complex.log (1/x) x := by
  have d := analytic (ρ := fun _ => x) (e := .Log 0#usize (.Symbol 1#usize))
    ⟨trivial,by simpa [eval,Euler.basis] using Complex.slitPlane_ne_zero hx⟩
    ⟨by simpa [eval,Euler.basis] using hx,trivial⟩
  simpa [eval,tangent,Euler.basis,vary] using! d

/-- Stage 5 differentiation, now on a neighbourhood: perturbing an argument
    by an unknown truncated tail changes the result by at most that order. -/
private theorem stable (b : Bool) :
    (fun p : ℂ × ℂ => outer b p.1 - outer b p.2) =O[𝓝 (0,0)] fun p => p.1 - p.2 := by
  cases b
  · exact (hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (Eventually.of_forall expSlope) (Complex.continuous_exp.continuousAt (x := 0))).hasStrictFDerivAt.isBigO_sub
  have h : HasStrictDerivAt (outer true) (-(1/(1-(0:ℂ)))) 0 := by
    refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun x => -(1/(1-x))) ?_ (by fun_prop (disch := norm_num))
    have c : ContinuousAt (fun x : ℂ => 1-x) 0 := by fun_prop
    filter_upwards [c.eventually (Complex.isOpen_slitPlane.eventually_mem (by simp))] with x hx
    simpa [outer,Function.comp_def] using! (logSlope _ hx).comp x ((hasDerivAt_id' x).const_sub 1)
  exact h.hasStrictFDerivAt.isBigO_sub

variable {α : Type} {s : Scale α} {k : ℕ} {f g : F α}

def partialSum (b : Bool) (n : ℕ) (x : ℂ) :=
  if b then Complex.logTaylor (n+1) (-x) else ∑ j ∈ Finset.range (n+1), x^j / j.factorial

private theorem remainder (b : Bool) (k : ℕ) :
    (fun x => outer b x - partialSum b k x) =O[𝓝 0] fun x => x^(k+1) := by
  cases b
  · apply IsBigO.of_bound (Real.exp 1)
    filter_upwards [eventually_norm_sub_lt (0:ℂ) one_pos] with x hx
    simp only [sub_zero] at hx
    refine (Complex.norm_exp_sub_sum_le_norm_mul_exp x (k+1)).trans ?_
    rw [norm_pow,mul_comm]; gcongr
  · have t : Tendsto (fun x : ℂ => -x) (𝓝 0) (𝓝 0) := by simpa using (tendsto_id (x := 𝓝 (0:ℂ))).neg
    refine ((Complex.log_sub_logTaylor_isBigO k).comp_tendsto t).trans ?_
    apply isBigO_of_le; intro x; simp

theorem composition (b : Bool) (a : Tail s k (f-g)) (u : Tail s 1 g) (pos : 1 ≤ k) :
    Tail s k (outer b ∘ f - partialSum b k ∘ g) := by
  have v : Tail s 1 f := by simpa using (a.relax pos).add u
  refine Tail.trans (g := outer b ∘ g) ?_ ?_
  · obtain ⟨l,h⟩ := a
    exact ⟨l,((stable b).comp_tendsto (v.vanish.prodMk_nhds u.vanish)).trans h⟩
  obtain ⟨l,h⟩ := (u.pow (k+1)).relax (Nat.le_succ k)
  exact ⟨l,((remainder b k).comp_tendsto u.vanish).trans h⟩
