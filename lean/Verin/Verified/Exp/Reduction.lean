module
public import Verin.Verified.Exp.Fixed
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Exp
open Enclosure

open Real exponential

structure Reduction (x : ℝ) (k : ℤ) (t : ℝ) (w d : Nat) : Prop where
  half : |t| ≤ 1/2
  small : d ≤ 2^w
  error : |x-k*log 2-t| * 2^w ≤ d

theorem reduction {x : ℝ} {w : Nat} {m l r : Integer} (hm : ScaledInt x w m) (hl : LogApprox w 3 l)
    (k : ℤ) (er : value r = value m - value l*k) (small : (value r).natAbs*2 < 2^w)
    {d : Nat} (ed : d = 1+3*k.natAbs) (fit : d ≤ 2^w) : Reduction x k (reduced r w) w d := by
  refine ⟨reduced_bound small,fit,?_⟩
  rw [← abs_of_pos (by positivity : (0:ℝ) < 2^w),← abs_mul]
  rw [show (x-k*log 2-reduced r w)*2^w = -((value m:ℝ)-x*2^w)+k*((value l:ℝ)-2^w*log 2) by
    rw [reduced,er]; push_cast; field_simp; ring]
  apply (abs_add_le _ _).trans; rw [abs_neg,abs_mul,ed]; push_cast
  simp only [Nat.cast_natAbs,Int.cast_abs]
  linarith [hm.close,mul_le_mul_of_nonneg_left hl.close (abs_nonneg (k:ℝ))]

theorem Reduction.delta {x k t w d} (h : Reduction x k t w d) : |x-k*log 2-t| ≤ 1 := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^w)
  rw [one_mul]; exact h.error.trans (by exact_mod_cast h.small)

theorem Reduction.near {x k t w d} (h : Reduction x k t w d) : |x-k*log 2| ≤ 2 := by
  have := h.delta; have := h.half; rw [abs_le] at *; constructor <;> linarith

theorem Reduction.result {x k t w d} (h : Reduction x k t w d) {a e : ℝ}
    (ha : |a - 2^w * exp t| ≤ 2*e) :
    |exp x-a*unit (k-w)| ≤ (2*e+4*d)*unit (k-w) := by
  have ex : exp x = (2:ℝ)^w * (exp t * exp (x-k*log 2-t)) * unit (k-w) := by
    have ek : exp (k*log 2) = unit k := by rw [← log_zpow]; exact exp_log (unit_pos k)
    rw [← exp_add,show t+(x-k*log 2-t) = x-k*log 2 by ring,exp_sub,ek,sub_eq_add_neg k,unit_add,
      show unit (-(w:ℤ)) = ((2:ℝ)^w)⁻¹ by simp [unit]]
    have := unit_pos k; field_simp
  rw [ex,← sub_mul,abs_mul,abs_of_pos (unit_pos _)]
  apply mul_le_mul_of_nonneg_right _ (unit_pos _).le
  apply (abs_sub_le _ (2^w*exp t) _).trans; rw [abs_sub_comm _ a]
  rw [show 2^w * (exp t * exp (x-k*log 2-t)) - 2^w * exp t =
      exp t * ((exp (x-k*log 2-t)-1)*2^w) by ring,abs_mul,abs_mul,abs_of_pos (exp_pos _),
      abs_of_pos (by positivity : (0:ℝ)<2^w)]
  have u := mul_le_mul_of_nonneg_right (abs_exp_sub_one_le h.delta) (by positivity : (0:ℝ)≤2^w)
  have l := mul_le_mul (half_bounds h.half).2 u (by positivity) (by norm_num)
  linarith [h.error]

@[irreducible] def block : Nat := 1048704
theorem block_eq : block = 1048704 := by unfold block; rfl

structure PointBound (x : ℝ) (p : Point) : Prop where
  good : valid p.value
  small : (value p.value).natAbs < 2^block
  near : ∃ k : ℤ, |x-k*log 2| ≤ 2 ∧ k-1048576 ≤ p.exponent.val ∧ p.exponent.val ≤ k
  error : |exp x - value p.value * unit p.exponent.val| ≤ p.error.val * unit p.exponent.val

theorem finish_spec (m : Integer) (e : U64) (d : U128) (k : I64) (w : U64) {x t : ℝ}
    (hw : w.val ≤ 1048576) (hd : d.val ≤ 2^66) (h : Reduction x k.val t w.val d.val)
    (a : Evaluated t w.val ((w.val+4)/64+1) (m,e)) : finish m e d k w
    ⦃ success (PointBound x) ⦄ := by
  unfold finish
  step as ⟨i,hi⟩; step as ⟨j,hj⟩; step as ⟨l,hl⟩; step as ⟨b,hb⟩; step as ⟨u,hu⟩
  split
  · simp
  have lo : core.num.I64.MIN.val = -(2^63) := by rfl
  have up : u.val = 2^64-1 := by rw [hu]; rfl
  have := block_eq
  signed_cast f hf; wide_cast g hg; step as ⟨z,hz⟩; signed_cast v hv; split
  · simp
  apply spec_bind (UScalar.cast_inBounds_spec .U64 b (by scalar_tac)); intro r hr
  apply spec_bind (IScalar.cast_inBounds_spec .I64 z (by scalar_tac)); intro y hy
  have ry : r.val = 2*e.val+4*d.val := by scalar_tac
  have ey : y.val = k.val-w.val := by omega
  simp only [spec_ok,success_ok]
  refine ⟨a.good,a.small.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),⟨k.val,h.near,?_,?_⟩,?_⟩
  · simp only; omega
  · simp only; omega
  · simp only [ry,ey]; push_cast; exact h.result a.approx
end Verin.Verified.Exp
