module
public import Verin.Verified.Interval.Arcosh
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Interval
open Enclosure Exp Real

open inverse_trigonometric

theorem complementSpec {x a run} (ha : Holds x a) (p : U64) (hp : p.val ≤ limit) (hr : ready (some run)) :
    complement a p run ⦃ success (Holds (√(1-x^2))) ⦄ := by
  unfold complement; apply spec_bind oneBall; intro o ho
  take_ok (sub_ball ho ha p hp) with b hb
  take_ok (add_ball ho ha p hp) with c hc
  take_ok (mul_ball hb hc p hp run hr) with d hd
  rw [show (1-x)*(1+x) = 1-x^2 by ring] at hd; exact root_spec hd p hp run hr

theorem smallSpec {m run} (hm : EndD m) (le : |real m| ≤ 1) (hr : ready (some run)) :
    inverse_trigonometric.small m run ⦃ success (fun _ => True) ⦄ := by
  have := limit_eq
  have h : Band (-4194304) 1 m := ⟨hm.good,hm.grid,le.trans_lt (by norm_num [unit])⟩
  unfold inverse_trigonometric.small
  take_ok (band_mul h h (by omega) (by omega) run hr) with a ha
  take_ok (shift_dyadic a (ha.1.bd (by omega)) 1#i64) with d hd
  rw [Enclosure.one_eq,bind_ok]; apply spec_bind (cmp_le hd.1 one_bd); intro _ _; simp

theorem arcsinArg {x : ℝ} (h : |x| ≤ 1) : arcsin x = Complex.arg ⟨√(1-x^2),x⟩ := by
  have a : 0 ≤ 1-x^2 := by nlinarith [abs_le.mp h]
  have n : ‖(⟨√(1-x^2),x⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def,Complex.normSq_apply]; simp only [← sq,sq_sqrt a]; simp
  rw [Complex.arg_of_re_nonneg (by exact sqrt_nonneg _),n,div_one]

theorem arccosArg {x : ℝ} (h : |x| ≤ 1) : arccos x = Complex.arg ⟨x,√(1-x^2)⟩ := by
  have a : 0 ≤ 1-x^2 := by nlinarith [abs_le.mp h]
  have n : ‖(⟨x,√(1-x^2)⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def,Complex.normSq_apply]; simp only [← sq,sq_sqrt a]; simp
  rw [Complex.arg_of_im_nonneg_of_ne_zero (by exact sqrt_nonneg _) (norm_ne_zero_iff.mp (by rw [n]; norm_num)),n,div_one]

theorem asinPoint {k e s run} (env : Atan.Environment k e s run) (hr : ready (some run))
    {m} (hm : EndD m) (le : |real m| ≤ 1) (p : U64) (hp : 3*p.val+112 ≤ 1048576) :
    arcsin_point k e s m p run ⦃ success (Holds (arcsin (real m))) ⦄ := by
  have := limit_eq; have g := guard; obtain ⟨_,_,tr⟩ := env.pi; have bm := hm.bd (by omega)
  simp only [arcsin_point,clone_eq,balls.exact,bind_ok]; step as ⟨i,ei⟩
  apply spec_bind (stepSize hm (by decide) (by decide) p (by omega)); intro j ej
  step as ⟨w,ew⟩; have sw : w.val ≤ limit := by omega
  apply spec_bind (Enclosure.point _ bm); intro x hx
  take_ok (complementSpec hx w sw hr) with y hy
  take_ok (smallSpec hm le hr) with small _hs
  rw [arcsinArg le]; split
  · take_ok (div_ball hx hy w sw run hr) with d hd
    rw [Box.right (show 0 < (⟨√(1-real m^2),real m⟩ : ℂ).re from (sqrt_nonneg _).lt_of_ne hd.1.symm)]
    exact Atan.inclusion env hr hd.2 w
  take_ok (div_ball hy hx w sw run hr) with d hd
  take_ok (Atan.inclusion env hr hd.2 w) with a ha
  take_ok (Box.circle tr w (by omega)) with q hq
  take_ok (Box.half hq) with b hb
  simp only [dyadic.Dyadic.is_negative,negative_eq _ bm.mant,← real_lt,bind_ok,decide_eq_true_eq]; split
  · rename_i n; rw [Box.lower (z := ⟨_,real m⟩) n]
    apply spec_bind (negative_ball hb); intro v hv; exact sub_ball hv ha w sw
  · rename_i n; rw [Box.upper (z := ⟨_,real m⟩) ((le_of_not_gt n).lt_of_ne hd.1.symm),bind_ok]; exact sub_ball hb ha w sw

theorem acosPoint {k e s run} (env : Atan.Environment k e s run) (hr : ready (some run))
    {m} (hm : EndD m) (le : |real m| ≤ 1) (p : U64) (hp : 3*p.val+112 ≤ 1048576) :
    arccos_point k e s m p run ⦃ success (Holds (arccos (real m))) ⦄ := by
  have := limit_eq; have g := guard; obtain ⟨_,_,tr⟩ := env.pi; have bm := hm.bd (by omega)
  simp only [arccos_point,clone_eq,balls.exact,bind_ok]; step as ⟨w,ew⟩; have sw : w.val ≤ limit := by omega
  apply spec_bind (Enclosure.point _ bm); intro x hx
  take_ok (complementSpec hx w sw hr) with y hy
  take_ok (smallSpec hm le hr) with small _hs; split
  · take_ok (div_ball hx hy w sw run hr) with d hd
    take_ok (Atan.inclusion env hr hd.2 w) with a ha
    take_ok (Box.circle tr w (by omega)) with q hq
    take_ok (Box.half hq) with b hb
    rw [arccos_eq_pi_div_two_sub_arcsin,arcsinArg le,Box.right (show 0 < (⟨√(1-real m^2),real m⟩ : ℂ).re from (sqrt_nonneg _).lt_of_ne hd.1.symm)]
    exact sub_ball hb ha w sw
  take_ok (div_ball hy hx w sw run hr) with d hd
  take_ok (Atan.inclusion env hr hd.2 w) with a ha
  rw [arccosArg le]
  simp only [dyadic.Dyadic.is_negative,negative_eq _ bm.mant,← real_lt,bind_ok,decide_eq_true_eq]; split
  · rename_i n; rw [Box.cut (z := ⟨real m,√(1-real m^2)⟩) n (sqrt_nonneg _)]
    take_ok (Box.circle tr w (by omega)) with q hq; exact add_ball hq ha w sw
  · rename_i n; rw [Box.right (z := ⟨real m,√(1-real m^2)⟩) ((le_of_not_gt n).lt_of_ne hd.1.symm)]; simp [ha]

noncomputable def arc (sine : Bool) := if sine then arcsin else arccos

theorem arcPoint {k e s run} (env : Atan.Environment k e s run) (hr : ready (some run))
    {m} (hm : EndD m) (le : |real m| ≤ 1) (sine : Bool) (p : U64) (hp : 3*p.val+112 ≤ 1048576) :
    inverse_trigonometric.point k e s m sine p run ⦃ success (Holds (arc sine (real m))) ⦄ := by
  cases sine
  · exact acosPoint env hr hm le p hp
  · exact asinPoint env hr hm le p hp
end Verin.Verified.Interval
