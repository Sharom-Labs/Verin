module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public noncomputable section
namespace Verin.Verified.Checking.ComplexIsolation
open Set Polynomial

/-- A rational upper bound on the Euclidean norm at Gaussian-rational inputs. -/
def taxicab (z : ℂ) : ℝ := |z.re| + |z.im|

theorem norm_le_taxicab (z : ℂ) : ‖z‖ ≤ taxicab z := by
  rw [← Complex.re_add_im z]
  conv_rhs => rw [Complex.re_add_im]
  refine (norm_add_le _ _).trans_eq ?_
  simp [taxicab, Complex.norm_real, Real.norm_eq_abs]

def Defect (f : ℂ → ℂ) (c d : ℂ) (R E : ℝ) : Prop :=
  ∀ x ∈ Metric.closedBall c R, ∀ y ∈ Metric.closedBall c R,
    ‖f x - f y - d * (x-y)‖ ≤ E * ‖x-y‖

/-- One Horner step on the first divided difference. The recurrence bounds
its variation without bounding two almost equal slopes separately. -/
theorem defect_horner {f : ℂ → ℂ} {a c d : ℂ} {R E B D : ℝ}
    (h : Defect f c d R E) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hc : ‖c‖ ≤ B) (hd : ‖d‖ ≤ D) :
    Defect (fun x => a+x*f x) c (f c+c*d) R (B*E + (R+R)*(D+E)) := by
  intro x hx y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hx hy
  have cc : c ∈ Metric.closedBall c R := Metric.mem_closedBall_self hR
  have hyc := h y (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy) c cc
  have hxy := h x (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx)
    y (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy)
  have lip {u v : ℂ} (e : ‖f u-f v-d*(u-v)‖ ≤ E*‖u-v‖) :
      ‖f u-f v‖ ≤ (D+E)*‖u-v‖ := by
    calc
      ‖f u-f v‖ = ‖d*(u-v) + (f u-f v-d*(u-v))‖ := by ring_nf
      _ ≤ ‖d*(u-v)‖ + ‖f u-f v-d*(u-v)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul, add_mul]; gcongr
  have Bpos : 0 ≤ B := (norm_nonneg _).trans hc
  have hx' := lip hxy
  have hy' := (lip hyc).trans (mul_le_mul_of_nonneg_left hy (add_nonneg (norm_nonneg _ |>.trans hd) hE))
  calc
    ‖a+x*f x-(a+y*f y)-(f c+c*d)*(x-y)‖ =
        ‖c*(f x-f y-d*(x-y)) + ((x-c)*(f x-f y) + (x-y)*(f y-f c))‖ := by ring_nf
    _ ≤ ‖c*(f x-f y-d*(x-y))‖ + (‖(x-c)*(f x-f y)‖ + ‖(x-y)*(f y-f c)‖) :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ B*(E*‖x-y‖) + (R*((D+E)*‖x-y‖) + ‖x-y‖*((D+E)*R)) := by
      simp only [norm_mul]
      gcongr
    _ = _ := by ring

/-- Banach on the inner closed disk gives existence. Contraction on the
outer disk excludes any other root in the rectangle, including its edge. -/
theorem isolate_of_defect {p : ℂ[X]} {c s d : ℂ} {r R E : ℝ} {region interior : Set ℂ}
    (rpos : 0 < r) (inner : Metric.closedBall c r ⊆ interior)
    (nested : interior ⊆ region) (outer : region ⊆ Metric.closedBall c R)
    (error : Defect p.eval c d R E)
    (rate : ‖1-s*d‖ + ‖s‖*E < 1/2)
    (drift : ‖s*p.eval c‖ < r/2) :
    (∃! z, z ∈ region ∧ p.IsRoot z) ∧
      (∀ z ∈ region, p.IsRoot z → z ∈ interior) := by
  let f : ℂ → ℂ := fun z => z-s*p.eval z
  have sn : s ≠ 0 := by
    intro h; simp [h] at rate; norm_num at rate
  have lip (x) (hx : x ∈ Metric.closedBall c R) (y) (hy : y ∈ Metric.closedBall c R) :
      dist (f x) (f y) ≤ (1/2 : ℝ)*dist x y := by
    have e := error x hx y hy
    simp only [dist_eq_norm]
    calc
      ‖f x-f y‖ = ‖(1-s*d)*(x-y) - s*(p.eval x-p.eval y-d*(x-y))‖ := by unfold f; ring_nf
      _ ≤ ‖(1-s*d)*(x-y)‖ + ‖s*(p.eval x-p.eval y-d*(x-y))‖ := norm_sub_le _ _
      _ ≤ (‖1-s*d‖ + ‖s‖*E)*‖x-y‖ := by
        rw [norm_mul,norm_mul,add_mul,mul_assoc]
        exact add_le_add_right (mul_le_mul_of_nonneg_left e (norm_nonneg s)) _
      _ ≤ _ := by gcongr
  have sub : Metric.closedBall c r ⊆ Metric.closedBall c R := fun _ h => outer (nested (inner h))
  have c_in : c ∈ Metric.closedBall c r := Metric.mem_closedBall_self rpos.le
  have maps : MapsTo f (Metric.closedBall c r) (Metric.closedBall c r) := by
    intro x hx
    have bound := lip x (sub hx) c (sub c_in)
    rw [Metric.mem_closedBall] at hx ⊢
    have e : dist (f c) c = ‖s * p.eval c‖ := by simp [f]
    linarith [dist_triangle (f x) (f c) c]
  let half : NNReal := ⟨1/2, by norm_num⟩
  have hcontract : ContractingWith half (maps.restrict f _ _) := by
    refine ⟨by change (1/2 : ℝ) < 1; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    exact lip x (sub x.property) y (sub y.property)
  obtain ⟨z,hz,fixed,_,_⟩ := hcontract.exists_fixedPoint' Metric.isClosed_closedBall.isComplete maps c_in (edist_ne_top _ _)
  have fixed_iff (x : ℂ) : f x = x ↔ p.IsRoot x := by
    change x-s*p.eval x = x ↔ p.eval x = 0
    rw [sub_eq_self, mul_eq_zero]
    simp [sn]
  have root := (fixed_iff z).mp fixed.eq
  have unique (y : ℂ) (hy : y ∈ region ∧ p.IsRoot y) : y = z := by
    have le := lip y (outer hy.1) z (sub hz)
    rw [(fixed_iff y).mpr hy.2, fixed.eq] at le
    exact dist_eq_zero.mp (by linarith [dist_nonneg (x := y) (y := z)])
  refine ⟨⟨z, ⟨nested (inner hz), root⟩, unique⟩, ?_⟩
  intro y hy hr
  rw [unique y ⟨hy,hr⟩]; exact inner hz

end Verin.Verified.Checking.ComplexIsolation
