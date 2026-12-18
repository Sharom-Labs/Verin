module
public import Cedar.Verified.Checking.Jet.Claims
import all Cedar.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Filter Topology Asymptotics Aeneas Std Result
open cedar_checking.core.jet cedar_checking.core.gaussian
namespace Cedar.Verified.Checking.Jet
open Returned Identity Derivative
variable {α : Type} {s : Scale α} {a b c r : Sparse} {x y : Mono} {run : Poly.Exec} {k l : Usize}

/-- A real two-sided pole requires *two* applications of `pole`. This
    wrapper keeps the local coordinates separate but the function fixed. -/
def direction (up : Bool) := if up then Direction.Positive else Direction.Negative

def endFilter (up : Bool) : Filter ℝ := if up then atTop else atBot

structure SideCheck (q : Filter ℝ) (f : ℝ → ℂ) (up : Bool) : Prop where
  success : ∃ (s : Scale ℝ) (e : Germ) (k : Usize) (c : Gaussian) (run : Poly.Exec) (D : ℝ → Prop),
    s.atPoint = q ∧ valid e ∧ Canonical c ∧ positive s ∧ Reads s (-(k.val:ℤ)) e D f ∧
    pole e k c (direction up) run = ok (.Ok true)

theorem SideCheck.tends {q : Filter ℝ} {f : ℝ → ℂ} {up : Bool} (a : SideCheck q f up) :
    Tendsto (Complex.re ∘ f) q (endFilter up) := by
  obtain ⟨s,e,k,c,run,D,rfl,ve,vc,pos,src,h⟩ := a.success
  have u := (infinite_limit_sound ve vc src (fun _ => pos) h).2.2
  cases up <;> exact u

/-- Opposite signs rule out every finite and both signed infinite
    real limits; they do not rule out escape in modulus. -/
theorem both_sides_sound {a : ℝ} {f : ℝ → ℂ} {left right : Bool}
    (l : SideCheck (𝓝[<] a) f left) (r : SideCheck (𝓝[>] a) f right) :
    let g := Complex.re ∘ f
    if left = right then Tendsto g (𝓝[≠] a) (endFilter left)
    else (∀ x : ℝ, ¬Tendsto g (𝓝[≠] a) (𝓝 x)) ∧ ¬Tendsto g (𝓝[≠] a) atTop ∧ ¬Tendsto g (𝓝[≠] a) atBot := by
  have hl := l.tends
  have hr := r.tends
  dsimp only
  rw [← nhdsLT_sup_nhdsGT]
  split
  · subst right; exact tendsto_sup.mpr ⟨hl,hr⟩
  rename_i ne
  simp only [tendsto_sup]
  cases left <;> cases right <;> try contradiction
  · change Tendsto _ _ atBot at hl
    change Tendsto _ _ atTop at hr
    exact ⟨fun x h => not_tendsto_nhds_of_tendsto_atBot hl x h.1,
      fun h => hl.not_tendsto disjoint_atBot_atTop h.1,fun h => hr.not_tendsto disjoint_atTop_atBot h.2⟩
  · change Tendsto _ _ atTop at hl
    change Tendsto _ _ atBot at hr
    exact ⟨fun x h => not_tendsto_nhds_of_tendsto_atTop hl x h.1,
      fun h => hr.not_tendsto disjoint_atBot_atTop h.2,fun h => hl.not_tendsto disjoint_atTop_atBot h.1⟩
