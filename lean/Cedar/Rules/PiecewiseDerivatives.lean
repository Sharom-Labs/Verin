module
public import Cedar.Rules.Piecewise
public import Cedar.Rules.Derivatives

public section
namespace Cedar.Rules
open Filter Topology

/-- On the interior of an effective branch region only its own derivative
matters. Neither the skipped values nor the tail need even be defined.
The selected value must be defined locally, so the default is immaterial. -/
theorem derivativePiecewise {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] {x : K} {u : K → E} {du : E}
    (pre post : K → List (Option Prop × Option E)) (c : K → Option Prop) (v : K → Option E)
    (before : ∀ᶠ t in 𝓝 x, ∀ b ∈ pre t, b.1 = some False)
    (selected : ∀ᶠ t in 𝓝 x, c t = some True)
    (defined : ∀ᶠ t in 𝓝 x, v t = some (u t)) (h : HasDerivAt u du x) :
    HasDerivAt (fun t => (choose (pre t ++ (c t,v t) :: post t)).getD 0) du x := by
  apply h.congr_of_eventuallyEq
  filter_upwards [before,selected,defined] with t earlier pick val
  rw [pick,piecewiseChoose _ _ _ _ earlier trivial,val]; rfl
end Cedar.Rules
