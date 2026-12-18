module
public import Verin.Verified.Checking.Jet.Leading
public import Verin.Verified.Checking.Evaluation
import all Verin.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Filter Topology Asymptotics Aeneas Std Result
open verin_checking.core.jet verin_checking.core.gaussian
namespace Verin.Verified.Checking.Jet
open Returned Identity Derivative
variable {α : Type} {s : Scale α} {a b c r : Sparse} {x y : Mono} {run : Poly.Exec} {k l : Usize}

open verin_checking.core.closed
open scoped ComplexOrder
variable {e : Germ} {dir : Direction} {g : Gaussian} {answer : ClosedKind}
  {env : Environment} {lits : Aeneas.Std.Slice verin_arithmetic.rational.Rational}

/-- The target is the denotation of the actual answer tree, not a
    coefficient inferred by a native leading-term search. -/
theorem limit_sound (s : Scale α) (ve : valid e) (table : Table env lits) (va : Valid answer)
    (h : verin_checking.core.jet.finite e answer lits run = ok (.Ok true)) :
    regular s e ∧ ∃ c, sourceDenotation env answer = some c ∧ Tendsto (value s e) s.atPoint (𝓝 c) := by
  simp only [verin_checking.core.jet.finite,core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return t,ht from h
  have he := eval_sound table run answer va ht
  cases t <;> simp [verin_checking.core.jet.unit] at h
  rename_i c
  obtain ⟨vc,ec⟩ := he
  obtain ⟨re,lim⟩ := leading s ve vc h
  exact ⟨re,_,by rw [sourceDenotation,ec];rfl,lim⟩

def sign : Direction → ℂ → Prop
  | .Positive => fun c => 0 < c
  | .Negative => fun c => c < 0
  | .Unsigned => fun c => c ≠ 0

private theorem sign_ok (vg : Canonical g)
    (h : pole e k g dir run = ok (.Ok true)) :
    k.val ≠ 0 ∧ sign dir (denote g) ∧
    verin_checking.core.jet.check e (.Leaf (scalar g)) 1#usize 0#usize run = ok (.Ok true) := by
  have vz : Canonical gZero := ⟨gZero_b.1.1,gZero_b.2.1⟩
  simp only [pole,zero_mk,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at h
  split at h
  · simp at h
  refine ⟨by scalar_tac,?_⟩
  cases dir <;> pair_return t,ht from h
  all_goals
    cases t <;> simp at h
    rename_i b
    cases b <;> simp [Gaussian.Insts.CoreCloneClone.clone,ratClone,verin_checking.core.jet.unit] at h
    refine ⟨?_,h⟩
  · simpa [Sound,relation,Translation.relation,sign,gZero_v] using truth_sound .Less vz vg run ht
  · simpa [Sound,relation,Translation.relation,sign,gZero_v] using truth_sound .Less vg vz run ht
  · simpa [Sound,relation,Translation.relation,sign,gZero_v] using truth_sound .NotEqual vg vz run ht

def target (q : Filter α) (f : F α) : Direction → Prop
  | .Positive => Tendsto (Complex.re ∘ f) q atTop
  | .Negative => Tendsto (Complex.re ∘ f) q atBot
  | .Unsigned => Tendsto f q (Bornology.cobounded ℂ)

/-- Escape in modulus in every case. For the two signed targets we
    additionally prove the sign of the infinity on the oriented path. -/
theorem limit_pole_sound (s : Scale α) (ve : valid e) (vg : Canonical g)
    (path : dir ≠ .Unsigned → positive s) (h : pole e k g dir run = ok (.Ok true)) :
    regular s e ∧ Tendsto (value s e / s.z ^ k.val) s.atPoint (Bornology.cobounded ℂ) ∧
    target s.atPoint (value s e / s.z ^ k.val) dir := by
  obtain ⟨p,hc,chk⟩ := sign_ok vg h
  obtain ⟨re,lim⟩ := leading s ve vg chk
  have nz : denote g ≠ 0 := by
    cases dir
    · exact (show 0 < denote g from hc).ne'
    · exact (show denote g < 0 from hc).ne
    · exact hc
  have far := escape p nz lim
  refine ⟨re,far,?_⟩
  cases dir
  · exact (signed p (path (by simp)) lim).1 (Complex.lt_def.mp hc).1
  · exact (signed p (path (by simp)) lim).2 (Complex.lt_def.mp hc).1
  · exact far
