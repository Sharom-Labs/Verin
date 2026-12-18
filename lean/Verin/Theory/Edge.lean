module
public import Verin.Theory.Turn
public import Verin.Theory.SturmChain
@[expose] public section
namespace Verin.Theory.Winding
open Real Filter Topology Polynomial SignType Verin.Theory.Sturm

/-- Argument modulo π, chosen in [0,π). -/
noncomputable def upper (z : ℂ) : ℝ := if z.im = 0 then 0 else if z.im < 0 then (-z).arg else z.arg

lemma upper_pos {z : ℂ} (h : 0 < z.re) :
    upper z = z.arg + if z.im < 0 then π else 0 := by
  unfold upper; split
  · rename_i e; simp [e,Complex.arg_eq_zero_iff.mpr ⟨h.le,e⟩]
  split
  · exact Complex.arg_neg_eq_arg_add_pi_of_im_neg (by assumption)
  simp

lemma upper_neg {z : ℂ} (h : z.re < 0) :
    upper z = (-z).arg + if 0 < z.im then π else 0 := by
  rcases lt_trichotomy z.im 0 with l|e|l
  · simp [upper,l,l.ne,l.not_gt]
  · simp [upper,e,Complex.arg_eq_zero_iff.mpr (show 0 ≤ (-z).re ∧ (-z).im = 0 by simp [e,h.le])]
  simp [upper,l,l.ne',l.not_gt,Complex.arg_neg_eq_arg_sub_pi_of_im_pos l]

lemma upper_open {z : ℝ → ℂ} {x : ℝ} (c : Continuous z) (h : (z x).im ≠ 0) :
    ContinuousAt (fun y => upper (z y)) x := by
  have k := (Complex.continuous_im.comp c).continuousAt (x := x)
  rcases h.lt_or_gt with l|l
  · apply ((Complex.continuousAt_arg (x := -z x) (Complex.mem_slitPlane_iff.mpr
      (.inr (by simp [l.ne])))).comp (f := -z) c.neg.continuousAt).congr_of_eventuallyEq
    filter_upwards [k.eventually_lt continuousAt_const l] with y hy
    change (z y).im < 0 at hy; simp [upper,hy,hy.ne]
  apply ((Complex.continuousAt_arg (x := z x) (Complex.mem_slitPlane_iff.mpr
    (.inr l.ne'))).comp c.continuousAt).congr_of_eventuallyEq
  filter_upwards [continuousAt_const.eventually_lt k l] with y hy
  change 0 < (z y).im at hy; simp [upper,hy.ne',hy.not_gt]

noncomputable def phase (p q : ℝ[X]) (z : ℝ → ℂ) (t : ℝ) :=
  2 * upper (z t) - (variations p q t : ℝ) * (2 * π)

/-- Across an imaginary-part zero the first sign comparison in the Sturm
chain cancels precisely the jump in `upper`, including tangencies. -/
lemma phase_pos {p q : ℝ[X]} {z : ℂ} {x : ℝ} (np : p ≠ 0)
    (i : p.eval x = z.im) (r : q.eval x = z.re) (pos : 0 < z.re) :
    2 * upper z - (variations p q x : ℝ) * (2 * π) =
    2 * z.arg - (variations q (-p % q) x : ℝ) * (2 * π) := by
  rw [upper_pos pos]
  rcases lt_trichotomy z.im 0 with l|e|l
  · rw [two (i.trans_lt l).ne (pos.trans_eq r.symm).ne',i,r,sign_neg l,sign_pos pos,
      ite_eq_left l,ite_eq_right (by decide : (-1:SignType) ≠ 1)]; push_cast; ring
  · have t : variations p q x = variations q (-p % q) x := by
      unfold variations; rw [sturmSeq_cons np,List.map_cons,i,e,List.signVariations_zero_cons]
    simp [e,t]
  rw [two (l.trans_eq i.symm).ne' (pos.trans_eq r.symm).ne',i,r,sign_pos l,sign_pos pos,
    ite_eq_right l.not_gt,ite_eq_left rfl]; simp

lemma phase_neg {p q : ℝ[X]} {z : ℂ} {x : ℝ} (np : p ≠ 0)
    (i : p.eval x = z.im) (r : q.eval x = z.re) (neg : z.re < 0) :
    2 * upper z - (variations p q x : ℝ) * (2 * π) =
    2 * (-z).arg - (variations q (-p % q) x : ℝ) * (2 * π) := by
  rw [upper_neg neg]
  rcases lt_trichotomy z.im 0 with l|e|l
  · rw [two (i.trans_lt l).ne (r.trans_lt neg).ne,i,r,sign_neg l,sign_neg neg,
      ite_eq_right l.not_gt,ite_eq_left rfl]; simp
  · have t : variations p q x = variations q (-p % q) x := by
      unfold variations; rw [sturmSeq_cons np,List.map_cons,i,e,List.signVariations_zero_cons]
    simp [e,t]
  rw [two (l.trans_eq i.symm).ne' (r.trans_lt neg).ne,i,r,sign_pos l,sign_neg neg,
    ite_eq_left l,ite_eq_right (by decide : (1:SignType) ≠ -1)]; push_cast; ring

lemma phaseContinuous {p q : ℝ[X]} {z : ℝ → ℂ} (c : Continuous z) (np : p ≠ 0)
    (i : ∀ y, p.eval y = (z y).im) (r : ∀ y, q.eval y = (z y).re) {x : ℝ} (nz : z x ≠ 0) :
    ContinuousAt (phase p q z) x := by
  by_cases h : (z x).im = 0
  · have u : q.eval x ≠ 0 := by rw [r]; exact fun e => nz (Complex.ext e h)
    have w := locally q (-p % q) x u
    have t := (Complex.continuous_re.comp c).continuousAt (x := x)
    rw [r] at u
    rcases u.lt_or_gt with l|l
    · have a := (Complex.continuousAt_arg (x := (-z) x) (Complex.mem_slitPlane_iff.mpr
        (.inl (by simpa using l)))).comp c.neg.continuousAt
      apply (((continuousAt_const (y := (2:ℝ))).mul a).sub (continuousAt_const
        (y := (variations q (-p % q) x : ℝ) * (2 * π)))).congr_of_eventuallyEq
      filter_upwards [w,t.eventually_lt continuousAt_const l] with y e k
      exact (phase_neg np (i y) (r y) k).trans (by rw [e]; rfl)
    have a := (Complex.continuousAt_arg (x := z x) (Complex.mem_slitPlane_iff.mpr (.inl l))).comp c.continuousAt
    apply (((continuousAt_const (y := (2:ℝ))).mul a).sub (continuousAt_const
      (y := (variations q (-p % q) x : ℝ) * (2 * π)))).congr_of_eventuallyEq
    filter_upwards [w,continuousAt_const.eventually_lt t l] with y e k
    exact (phase_pos np (i y) (r y) k).trans (by rw [e]; rfl)
  apply (((continuousAt_const (y := (2:ℝ))).mul (upper_open c h)).sub (continuousAt_const
    (y := (variations p q x : ℝ) * (2 * π)))).congr_of_eventuallyEq
  filter_upwards [locally p q x (by rwa [i])] with y e; unfold phase; rw [e]; rfl

lemma phaseAngle (p q : ℝ[X]) (z : ℝ → ℂ) (x : ℝ) (nz : z x ≠ 0) :
    (phase p q z x : Angle) = ((2 * (z x).arg : ℝ) : Angle) := by
  unfold phase; rw [Angle.coe_sub,← nsmul_eq_mul,Angle.coe_nsmul,Angle.coe_two_pi,nsmul_zero,sub_zero]
  have a : (π : Angle) + π = 0 := by rw [← Angle.coe_add,← two_mul,Angle.coe_two_pi]
  have b : (((2 * (-(z x)).arg : ℝ) : Angle)) = ((2 * (z x).arg : ℝ) : Angle) := by
    rw [two_mul,two_mul,Angle.coe_add,Angle.coe_add,Complex.arg_neg_coe_angle nz,add_add_add_comm,a,add_zero]
  unfold upper; split
  · rename_i h
    rcases lt_or_ge (z x).re 0 with l|l
    · rw [Complex.arg_eq_pi_iff.mpr ⟨l,h⟩,Angle.coe_two_pi,mul_zero,Angle.coe_zero]
    rw [Complex.arg_eq_zero_iff.mpr ⟨l,h⟩]
  split
  · exact b
  rfl
end Verin.Theory.Winding
