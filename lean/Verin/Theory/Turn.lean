module
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Order.IntermediateValue
@[expose] public section
namespace Verin.Theory.Winding
open Real Filter Topology

abbrev unitInterval := Set.Icc (0 : ℝ) 1

/-- Twice the continuous change of argument. Doubling makes the two
opposite rays of a Sturm crossing equivalent without choosing a square root. -/
def Turn (z : ℝ → ℂ) (d : ℝ) : Prop :=
  ∃ a : ℝ → ℝ, ContinuousOn a unitInterval ∧
    (∀ t ∈ unitInterval, (a t : Angle) = ((2 * (z t).arg : ℝ) : Angle)) ∧ a 1 - a 0 = d

lemma fixed {f : ℝ → ℝ} (c : ContinuousOn f unitInterval)
    (h : ∀ t ∈ unitInterval, (f t : Angle) = 0) : f 1 = f 0 := by
  let g := unitInterval.domRestrict f
  have cg : Continuous g := continuousOn_iff_continuous_domRestrict.mp c
  have lc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro x
    have k : ContinuousAt (fun y => g y - g x) x := cg.continuousAt.sub continuousAt_const
    filter_upwards [k.eventually_lt continuousAt_const (by simpa using pi_pos : g x - g x < π),
      continuousAt_const.eventually_lt k (by simpa using neg_lt_zero.mpr pi_pos : -π < g x - g x)] with y u l
    have e : ((g y - g x : ℝ) : Angle) = 0 := by rw [Angle.coe_sub,show (g y : Angle) = 0 from h _ y.2,
      show (g x : Angle) = 0 from h _ x.2,sub_zero]
    have r := (Angle.toReal_coe_eq_self_iff (θ := g y - g x)).mpr ⟨l,le_of_lt u⟩
    rw [e,Angle.toReal_zero] at r; exact sub_eq_zero.mp r.symm
  exact lc.apply_eq_of_preconnectedSpace ⟨1,by simp [unitInterval]⟩ ⟨0,by simp [unitInterval]⟩

lemma Turn.unique {z d e} (a : Turn z d) (b : Turn z e) : d = e := by
  obtain ⟨u,cu,hu,rfl⟩ := a; obtain ⟨v,cv,hv,rfl⟩ := b
  have t := fixed (cu.sub cv) (by intro x hx; rw [Pi.sub_apply,Angle.coe_sub,hu x hx,hv x hx,sub_self])
  simp only [Pi.sub_apply] at t; linarith

lemma Turn.mul {z w : ℝ → ℂ} {d e} (a : Turn z d) (b : Turn w e)
    (nz : ∀ t ∈ unitInterval, z t * w t ≠ 0) : Turn (fun t => z t * w t) (d+e) := by
  obtain ⟨u,cu,hu,rfl⟩ := a; obtain ⟨v,cv,hv,rfl⟩ := b
  refine ⟨fun t => u t + v t, cu.add cv, ?_, by ring⟩
  intro x hx; rw [Angle.coe_add,hu x hx,hv x hx,two_mul,two_mul,two_mul,Angle.coe_add,
    Angle.coe_add,Angle.coe_add,Complex.arg_mul_coe_angle (left_ne_zero_of_mul (nz x hx))
      (right_ne_zero_of_mul (nz x hx))]; abel

lemma principal {z : ℝ → ℂ} (c : Continuous z) (s : ∀ t ∈ unitInterval, z t ∈ Complex.slitPlane) :
    Turn z (2 * (z 1).arg - 2 * (z 0).arg) :=
  ⟨fun x => 2 * (z x).arg, continuousOn_const.mul (Complex.continuousOn_arg.comp c.continuousOn s),
    fun _ _ => rfl, rfl⟩

lemma rotate {z : ℝ → ℂ} (c : Continuous z) {r : ℂ} (s : ∀ t ∈ unitInterval, r*z t ∈ Complex.slitPlane) :
    Turn z (2 * (r*z 1).arg - 2 * (r*z 0).arg) := by
  refine ⟨fun x => 2 * (r*z x).arg - 2 * r.arg,
    (continuousOn_const.mul (Complex.continuousOn_arg.comp (continuous_const.mul c).continuousOn s)).sub
      continuousOn_const, ?_, by ring⟩
  intro x hx; have nz := Complex.slitPlane_ne_zero (s x hx)
  rw [Angle.coe_sub,two_mul,two_mul,two_mul,Angle.coe_add,Angle.coe_add,Angle.coe_add,
    Complex.arg_mul_coe_angle (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)]; abel
end Verin.Theory.Winding
