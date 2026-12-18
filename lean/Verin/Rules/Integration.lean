module
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

public section
namespace Verin.Rules
open Filter Topology

variable {K : Type*} [RCLike K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  {s : Set K} {f F : K → E}

/-- On one open component, an indefinite integral denotes a choice of
primitive modulo a constant. For complex inputs continuity alone does
not guarantee existence, even locally. Do not choose a global branch. -/
def IntegralDenotes (s : Set K) (f F : K → E) : Prop :=
  IsOpen s ∧ IsConnected s ∧ ContinuousOn f s ∧
  ∃ G : K → E, (∀ x ∈ s, HasDerivAt G (f x) x) ∧ ∃ c, s.EqOn F (G · + c)

theorem derivativeIntegral (h : IntegralDenotes s f F) {x : K} (hx : x ∈ s) :
    HasDerivAt F (f x) x := by
  obtain ⟨o,_,_,G,d,c,e⟩ := h
  exact ((d x hx).add_const c).congr_of_eventuallyEq (e.eventuallyEq_of_mem (o.mem_nhds hx))

/-- Restrict to each connected open component where all guards hold,
the integrand is continuous and the answer differentiable. The checked
equality determines the primitive up to a single additive constant. -/
theorem antiderivativeCertificate (o : IsOpen s) (conn : IsConnected s)
    (hc : ContinuousOn f s) (d : DifferentiableOn K F s) (eq : s.EqOn (deriv F) f) :
    IntegralDenotes s f F ∧ ∀ G, IntegralDenotes s f G → ∃ c, s.EqOn F (G · + c) := by
  constructor
  · refine ⟨o,conn,hc,F,fun x hx => ?_,0,by simp [Set.EqOn]⟩
    rw [← eq hx]; exact (d.differentiableAt (o.mem_nhds hx)).hasDerivAt
  · intro G g
    exact o.exists_eq_add_of_deriv_eq conn.isPreconnected d
      (fun x hx => (derivativeIntegral g hx).differentiableAt.differentiableWithinAt)
      (fun _ hx => (eq hx).trans (derivativeIntegral g hx).deriv.symm)

theorem antiderivativeLogAbs {u : ℝ → ℝ} {x du : ℝ} (d : HasDerivAt u du x) (nz : u x ≠ 0) :
    HasDerivAt (fun t => Real.log |u t|) (du / u x) x := by
  simpa only [Real.log_abs] using d.log nz

/-- Real-path existence, with an arbitrary base point. -/
theorem integralRealPath {s : Set ℝ} {f : ℝ → ℂ} (o : IsOpen s) (conn : IsConnected s)
    (hc : ContinuousOn f s) {a : ℝ} (ha : a ∈ s) :
    IntegralDenotes s f (fun x => ∫ t in a..x, f t) := by
  refine ⟨o,conn,hc,(fun x => ∫ t in a..x, f t),?_,0,by simp [Set.EqOn]⟩
  intro x hx
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.mono (conn.isPreconnected.ordConnected.uIcc_subset ha hx)).intervalIntegrable
    (hc.stronglyMeasurableAtFilter o _ hx) (hc.continuousAt (o.mem_nhds hx))

theorem integralComplexDisk {z : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (d : DifferentiableOn ℂ f (Metric.ball z r)) : ∃ F, IntegralDenotes (Metric.ball z r) f F := by
  obtain ⟨F,h⟩ := d.isExactOn_ball
  exact ⟨F,Metric.isOpen_ball,(convex_ball z r).isConnected ⟨z,Metric.mem_ball_self hr⟩,
    d.continuousOn,F,h,0,by simp [Set.EqOn]⟩
