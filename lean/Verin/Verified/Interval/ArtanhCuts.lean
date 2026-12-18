module
public import Verin.Verified.Interval.Artanh
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Interval
open Enclosure Exp Real

open inverse_hyperbolic_tangent

def Encloses (z : Option ℂ) (v : complex.Complex) := ∃ w, z = some w ∧ box w v

theorem onAxis {x : ℝ} {v : complex.Complex} (h : |x| ≠ 1) (a : Holds (part x) v.real)
    (b : Holds ((Complex.arg (1+x : ℝ)-Complex.arg (1-x : ℝ))/2) v.imaginary) :
    Encloses (Rules.artanhValue x) v := by
  have nz : (1:ℝ)-x^2 ≠ 0 := by intro e; apply h; nlinarith [sq_abs x,abs_nonneg x]
  rw [Rules.artanhAt _ (by exact_mod_cast nz)]
  refine ⟨_,rfl,?_⟩
  rw [show (1:ℂ)+x = ↑(1+x:ℝ) by push_cast; rfl,show (1:ℂ)-x = ↑(1-x:ℝ) by push_cast; rfl]
  simpa only [box,part,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.sub_re,Complex.sub_im,Complex.log_ofReal_re,Complex.log_im] using And.intro a b

theorem interior {x : ℝ} {v : complex.Complex} (lo : -1 < x) (hi : x < 1) (h : box (part x) v) :
    Encloses (Rules.artanhValue x) v := by
  apply onAxis (by exact (abs_lt.mpr ⟨lo,hi⟩).ne) h.1
  rw [Complex.arg_ofReal_of_nonneg (by linarith : 0 ≤ 1+x),Complex.arg_ofReal_of_nonneg (by linarith : 0 ≤ 1-x),sub_self,zero_div]
  exact h.2

set_option maxHeartbeats 1200000 in
theorem artanhReal {c t k u v run} (env : Log.Environment c t run) (tr : Trig.Environment k u v run)
    (hr : ready (some run)) {x a} (ha : FitsB x a) (p : U64) (hp : p.val+48 ≤ 1048576) :
    real_artanh c t k a p run ⦃ success (Encloses (Rules.artanhValue x)) ⦄ := by
  have := limit_eq; have g := guard; have ⟨l,u⟩ := (interval _ _).mp ha.mem
  simp only [real_artanh,Enclosure.one_eq,bind_ok]
  take_ok (lower_spec ha (by omega)) with m em; have bm := em.1.bd (by omega)
  take_ok (upper_spec ha (by omega)) with n en; have bn := en.1.bd (by omega)
  apply spec_bind (negate _ one_bd); rintro d ⟨bd,ed⟩; rw [one_val] at ed
  apply spec_bind (cmp_gt bm bd); rintro _ rfl; simp only [decide_eq_true_eq,ed]; split
  · apply spec_bind (cmp_lt bn one_bd); rintro _ rfl; simp only [decide_eq_true_eq,one_val]; split
    · have lo : -1 < x := by linarith [em.2];
      have hi : x < 1 := by linarith [en.2]
      have reg : Region true (real a.midpoint) (real a.radius) := by
        simp [Region]; rw [← lt_sub_iff_add_lt,abs_lt]; constructor <;> linarith [em.2,en.2]
      take_ok (nearZero ha tinyPart p (by omega) hr) with opt hopt; cases opt with
      | some b =>
        simp; apply spec_bind (Box.liftReal (hopt b rfl)); intro z hz; simp [interior lo hi hz]
      | none =>
        simp; take_ok (realPart env hr ha true reg p (by omega)) with b hb
        apply spec_bind (Box.liftReal hb); intro z hz; simp [interior lo hi hz]
    step as ⟨w,ew⟩; take_ok (Box.circle tr w (by omega)) with q hq
    take_ok (Box.half hq) with b hb
    apply spec_bind (cmp_gt bm one_bd); rintro _ rfl; simp only [decide_eq_true_eq,one_val]; split
    · have reg : Region false (real a.midpoint) (real a.radius) := by simp [Region]; linarith [em.2,le_abs_self (real a.midpoint)]
      take_ok (realPart env hr ha false reg p (by omega)) with y hy
      apply spec_bind (negative_ball hb); intro z hz; rw [spec_ok,success_ok]
      apply onAxis (by linarith [em.2,le_abs_self x]) hy
      rw [Complex.arg_ofReal_of_nonneg (by linarith [em.2] : 0 ≤ 1+x),Complex.arg_ofReal_of_neg (by linarith [em.2] : 1-x < 0),zero_sub,neg_div]; exact hz
    apply spec_bind (cmp_lt bn bd); rintro _ rfl; simp only [decide_eq_true_eq,ed]; split
    · exfalso; linarith
    · simp
  step as ⟨w,ew⟩; take_ok (Box.circle tr w (by omega)) with q hq
  take_ok (Box.half hq) with b hb
  apply spec_bind (cmp_gt bm one_bd); rintro _ rfl; simp only [decide_eq_true_eq,one_val]; split
  · exfalso; linarith
  apply spec_bind (cmp_lt bn bd); rintro _ rfl; simp only [decide_eq_true_eq,ed]; split
  · have reg : Region false (real a.midpoint) (real a.radius) := by simp [Region]; linarith [en.2,neg_le_abs (real a.midpoint)]
    take_ok (realPart env hr ha false reg p (by omega)) with y hy
    rw [spec_ok,success_ok]; apply onAxis (by linarith [en.2,neg_le_abs x]) hy
    rw [Complex.arg_ofReal_of_neg (by linarith [en.2] : 1+x < 0),Complex.arg_ofReal_of_nonneg (by linarith [en.2] : 0 ≤ 1-x),sub_zero]; exact hb
  · simp
end Verin.Verified.Interval
