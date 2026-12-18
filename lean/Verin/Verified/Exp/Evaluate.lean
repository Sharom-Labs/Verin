module
public import Verin.Verified.Exp.Square
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Exp
open Enclosure

open Real exponential

theorem pow_two (w : U64) (hw : w.val ≤ 3*limit) : fixed.power_of_two w
    ⦃ z => valid z ∧ room z ∧ value z = (2:ℤ)^w.val ⦄ := by
  have := space; simp only [fixed.power_of_two,Integer.ONE,Integer.small,bind_ok,fixed.shift_left]
  apply spec_mono (left ⟨.Small 1#i64⟩ trivial w (by simp [limbs]; omega)); rintro z ⟨hz,ez⟩
  rw [show value ⟨.Small 1#i64⟩ = 1 by rfl,one_mul] at ez
  refine ⟨hz,has_room (Nat.lt_of_le_of_lt (bits_le hz (n := w.val+1) ?_) (by omega)),ez⟩
  rw [ez,Int.natAbs_pow]; exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem begin_series {n w : Nat} (u : ℝ) {s : S} {a : M} (hs : Sized n s) (ha : count a = n)
    (ea : number a = 2^w) (e : difference s = number a) : Series n w u s a 0 := by
  refine ⟨ha,hs,?_,?_⟩ <;> simp [e,ea,partialExp]

theorem init_relative {n w t j b s a} (h : Series n w t s a j) (ht : |t| ≤ 1/2)
    (small : |t| * 2^b ≤ 1) (stop : 2^(w+1) ≤ 2^(b*(j+1))*(j+1).factorial)
    {m e : Nat} (eq : m = (difference s).natAbs) (ee : e = 4*j+2) : Rel w (exp t) m e := by
  have err := tail_exp (by omega : 0 < j+1) (show |t| ≤ 1 by linarith) small stop
  have z := (abs_sub_le _ _ _).trans (add_le_add h.sum err)
  have lo := (half_bounds ht).1
  unfold Rel; rw [eq,ee]; simp
  have d := (abs_abs_sub_abs_le_abs_sub (difference s:ℝ) ((2:ℝ)^w*exp t)).trans z
  rw [abs_of_pos (by positivity : (0:ℝ)<2^w*exp t)] at d
  nlinarith

noncomputable def reduced (x : Integer) (w : Nat) := (value x:ℝ)/2^w

theorem reduced_bound {x : Integer} {w : Nat} (h : (value x).natAbs*2 < 2^w) : |reduced x w| ≤ 1/2 := by
  have t : |(value x:ℝ)| * 2 < 2^w := by exact_mod_cast (show |value x| * 2 < (2:ℤ)^w by rw [← Int.natCast_natAbs]; exact_mod_cast h)
  rw [reduced,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^w),div_le_iff₀ (by positivity)]; linarith

theorem small_u {x : Integer} {w s b : Nat} (h : (value x).natAbs < 2^b) (l : b < w) :
    |reduced x w / 2^s| * 2^(w+s-b) ≤ 1 := by
  rw [reduced,div_div,← pow_add,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^(w+s)),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity),one_mul]
  have ub : |(value x:ℝ)| < 2^b := by exact_mod_cast (show |value x| < (2:ℤ)^b by rw [← Int.natCast_natAbs]; exact_mod_cast h)
  apply (mul_le_mul_of_nonneg_right ub.le (by positivity : (0:ℝ) ≤ 2^(w+s-b))).trans
  rw [← pow_add,Nat.add_sub_of_le (by omega)]

theorem twice_fit {m b w : Nat} (h : m < 2^b) (l : b < w) : m*2 < 2^w :=
  (Nat.mul_lt_mul_of_pos_right h (by decide : 0 < 2)).trans_le (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) l)

set_option maxHeartbeats 2000000 in
theorem evaluate_spec (x : Integer) (hx : valid x) (rx : room x) (w s : U64) (hw : w.val ≤ limit)
    (hs : s.val ≤ w.val) (b : U64) (hb : fixed.bits x = ok b) (fit : (value x).natAbs < 2^b.val)
    (lt : b.val < w.val) (run : Exec) (hr : ready (some run)) : exponential.evaluate x w s run
    ⦃ success (Evaluated (reduced x w.val) w.val ((w.val+4)/64+1)) ⦄ := by
  have lim := limit_eq; have sp := space
  let u := reduced x w.val / 2^s.val
  have ht := reduced_bound (x := x) (twice_fit fit lt)
  have hu : |u| ≤ 1/2 := scaled_half ht _
  unfold exponential.evaluate
  step as ⟨i,hi⟩; rw [hb,bind_ok]
  step as ⟨d,hd⟩; step as ⟨t,tt⟩
  apply spec_bind (terms d t (by omega) (by omega) (by omega) (by omega)); rintro l ⟨pl,sl,stop⟩
  step as ⟨j,hj⟩
  apply spec_bind (width w (by omega)); intro n hn
  take_ok (from_int x hx rx n) with arg ha
  apply spec_bind (pow_two w (by omega)); rintro one ⟨ho,ro,eo⟩
  take_ok (from_int one ho ro n) with a h₀
  have ea := h₀.2; rw [eo,Int.natAbs_pow] at ea
  apply spec_bind (init n); rintro z ⟨hz,ez⟩
  mut_ok (accumulate z a false hz h₀.1) with r hrs
  rw [negative_eq x hx,bind_ok]
  have start := begin_series (w := w.val) u hrs.1 h₀.1 ea (by rw [hrs.2,ez]; simp [signed])
  have neg : decide (value x < 0) = decide (u < 0) := by
    simp [u,reduced,div_lt_iff₀ (by positivity : (0:ℝ)<2^w.val),
      div_lt_iff₀ (by positivity : (0:ℝ)<2^s.val)]
  have mag : (number arg:ℝ) / 2^i.val = |u| := by
    simp [u,reduced,ha.2,abs_div,hi,pow_add,div_div]
  take_ok (series_spec start _ arg _ i j run hr (by omega) ha.1 neg hu mag) with result hres
  obtain ⟨v,term,p⟩ := result; simp only at hres
  simp
  apply spec_bind (total v hres.size (by omega)); rintro y ⟨hy,ey,ry⟩
  take_ok (from_int y hy ry n) with m hm
  step as ⟨e,he⟩; step as ⟨f,hf⟩
  have sj : j.val+1 = l.val := by omega
  rw [tt,hd,hi,← sj] at stop
  have rel := init_relative hres hu (small_u fit lt) stop (m := number m) (e := f.val)
    (by rw [hm.2,ey]) (by omega)
  rw [← hn,← hm.1]
  exact squaring m term p w s f run hr ht (by rw [hm.1]; omega) (hres.width.trans hm.1.symm) rel
end Verin.Verified.Exp
