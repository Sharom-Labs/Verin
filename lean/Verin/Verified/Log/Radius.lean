module
public import Verin.Verified.Log.Point
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Log
open Enclosure Exp Real

open dyadic rounding

theorem band_low {l h a} (ha : Band l h a) (p : 0 < real a) : unit l ≤ real a := by
  have u := (unit_mono.mpr (ha.lower p.ne')).trans (abs_fit_exp (mt (real_zero a).mpr p.ne'))
  rwa [abs_of_pos p] at u

theorem ratio_range {a b} (ha : Band (-1048576) 1048576 a) (hb : Band (-1048576) 1048577 b)
    (p : 0 < real a) (q : 0 < real b) :
    unit (-2097153) ≤ real a / real b ∧ real a / real b < unit 2097152 := by
  have u := ha.high; have v := hb.high; rw [abs_of_pos p] at u; rw [abs_of_pos q] at v
  rw [le_div_iff₀ q,div_lt_iff₀ q]; constructor
  · apply (mul_le_mul_of_nonneg_left v.le (unit_pos _).le).trans
    rw [← unit_add,show (-2097153:ℤ)+1048577 = -1048576 by decide]; exact band_low ha p
  · apply u.trans_le
    apply _root_.le_trans _ (mul_le_mul_of_nonneg_left (band_low hb q) (unit_pos _).le)
    rw [← unit_add,show (2097152:ℤ)+ -1048576 = 1048576 by decide]

theorem spread {x : ℝ} {b o} (lo : unit (-2097153) ≤ x) (hi : x < unit 2097152)
    (r : Rounded x rp.val .TowardPositiveInfinity (b,o)) :
    Band (-2097183) 2097153 b ∧ x ≤ real b := by
  have u := upper_of r ((unit_pos _).le.trans lo)
  have ub : x ≤ real b := u.bound
  have pos := (unit_pos _).trans_le (lo.trans ub)
  have bd : Bounded b := u.bd
  have sm := real_upper (show precision b 30 from u.short)
  rw [abs_of_pos pos] at sm
  have grid := unit_mono.mp ((lo.trans ub).trans sm.le)
  refine ⟨⟨bd.toCanonical,on_grid (by omega),?_⟩,ub⟩
  have len := length _ bd.mant bd.cap
  cases eq : Integer.bit_length b.mantissa <;> simp [eq] at len
  rename_i n
  have lower := Top.lower (a := b) (t := b.exponent.val+n.val) ⟨n.val,rfl,len⟩ (mt (real_zero b).mpr pos.ne')
  have err := (r.error _ len).1
  norm_num [rp_eq] at err
  have t := unit_mono.mpr (show b.exponent.val+n.val-30+2 ≤ b.exponent.val+n.val by omega)
  rw [unit_add _ 2,show unit 2 = 4 by norm_num [unit]] at t
  rw [abs_of_pos pos] at lower ⊢
  rw [show (2097153:ℤ) = 2097152+1 by decide,unit_add,show unit 1 = 2 by simp [unit]]
  linarith [le_abs_self (real b-x)]

theorem widen {x : ℝ} {a b d s o} (ha : Window (-1048576) 1048576 x a)
    (c : Window (-1048606) 130 (log (real a.midpoint)) b)
    (p : 0 < real a.radius) (q : real a.radius < real a.midpoint)
    (hd : Band (-1048576) 1048577 d) (ed : real d = real a.midpoint-real a.radius)
    (r : Rounded (real a.radius/real d) rp.val .TowardPositiveInfinity (s,o)) :
    balls.widen b s ⦃ success (Holds (log x)) ⦄ := by
  have pd : 0 < real d := by linarith
  obtain ⟨lo,hi⟩ := ratio_range ha.spread hd p pd
  obtain ⟨hs,us⟩ := spread lo hi r
  apply widen_spec (c.mono (by decide) (by decide)) hs (by rw [limit_eq]; decide)
  have hm := ha.mem
  apply (log_change pd (by linarith [(abs_le.mp hm).1]) (by linarith)).trans
  exact (div_le_div_of_nonneg_right hm pd.le).trans us
end Verin.Verified.Log
