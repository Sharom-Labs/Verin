module
public import Verin.Verified.Exp.Narrow
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Exp
open Enclosure

open Real

theorem half_log : (1:ℝ)/2 ≤ log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
  rw [log_inv] at h; linarith

theorem gap {m r : ℝ} {p q} (a : PointBound (m-r) p) (b : PointBound (m+r) q)
    (pos : 0 ≤ r) (small : r ≤ 1048576) :
    |p.exponent.val-q.exponent.val| ≤ 5242888 := by
  obtain ⟨i,hi,li,ui⟩ := a.near; obtain ⟨j,hj,lj,uj⟩ := b.near
  have bound : |((i:ℝ)-j)*log 2| ≤ 2097156 := by rw [abs_le] at hi hj ⊢; constructor <;> linarith
  rw [abs_mul,abs_of_pos (by linarith [half_log] : 0 < log 2)] at bound
  have e : |i-j| ≤ 4194312 := by
    exact_mod_cast (show |(i:ℝ)-j| ≤ 4194312 by linarith [mul_le_mul_of_nonneg_left half_log (abs_nonneg ((i:ℝ)-j))])
  rw [abs_le] at e ⊢; omega

theorem hull {x y t : ℝ} {l h : ℤ} {a b} (ha : Window l h x a) (hb : Window l h y b)
    (cap : h+2-l ≤ limit) (lo : x ≤ t) (hi : t ≤ y) : balls.hull a b ⦃ success (Holds t) ⦄ := by
  simp only [balls.hull,ball.Ball.impl.midpoint,ball.Ball.impl.radius,bind_ok]
  take_ok (band_sub ha.centre ha.spread (by omega)) with u hu
  take_ok (band_add hb.centre hb.spread (by omega)) with v hv
  take_ok (band_add hu.1 hv.1 (by omega)) with z hz
  take_ok (shift_dyadic _ (hz.1.bd (by omega)) (-1)#i64) with m hm
  take_ok (band_sub hv.1 hu.1 (by omega)) with d hd
  take_ok (shift_dyadic _ (hd.1.bd (by omega)) (-1)#i64) with r hr
  apply spec_bind (magnitude_abs r hr.1); rintro s ⟨hs,es⟩
  apply new_ball _ _ hm.1 hs
  have e : unit ((-1)#i64:I64).val = 1/2 := by change unit (-1) = _; norm_num [unit]
  rw [hm.2.1,es,hr.2.1,e,hz.2,hd.2,hu.2,hv.2]
  apply _root_.le_trans _ (le_abs_self _)
  rw [abs_le]; constructor <;> linarith [(abs_le.mp ha.mem).1,(abs_le.mp hb.mem).2]

theorem wide {m r x : ℝ} {p q a b} (hp : PointBound (m-r) p) (hq : PointBound (m+r) q)
    (ha : Window (p.exponent.val-30) (p.exponent.val+block+1) (exp (m-r)) a)
    (hb : Window (q.exponent.val-30) (q.exponent.val+block+1) (exp (m+r)) b)
    (small : r ≤ 1048576) (mem : |x-m| ≤ r) : balls.hull a b ⦃ success (Holds (exp x)) ⦄ := by
  have dist := gap hp hq ((abs_nonneg _).trans mem) small
  rw [abs_le] at dist mem
  have := limit_eq; have := block_eq
  apply hull (l := min p.exponent.val q.exponent.val - 30) (h := max p.exponent.val q.exponent.val + block + 1)
    (ha.mono (by omega) (by omega)) (hb.mono (by omega) (by omega)) (by omega) <;> rw [exp_le_exp] <;> linarith
end Verin.Verified.Exp
