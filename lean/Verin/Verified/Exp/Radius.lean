module
public import Verin.Verified.Exp.Band
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Exp
open Enclosure

open dyadic rounding

theorem band_mul {l h a u v b} (ha : Band l h a) (hb : Band u v b) (ca : h-l ≤ limit) (cb : v-u ≤ limit)
    (run : Exec) (hr : ready (some run)) : dyadic.Dyadic.multiply a b run
    ⦃ success (fun c => Band (l+u) (h+v) c ∧ real c = real a*real b) ⦄ := by
  have x := ha.bd ca; have y := hb.bd cb
  have := space; have la := x.size; have lb := y.size
  unfold dyadic.Dyadic.multiply
  apply spec_bind (multiply_spec _ _ x.mant y.mant run hr (by omega))
  rintro _ ⟨m,rfl,hm,em⟩; simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  signed_cast i hi; signed_cast j hj; step as ⟨e,he⟩
  have lm := product_limbs hm em
  have cap : workspace (limbs m) := by have := limit_eq; unfold workspace; omega
  apply spec_mono (normalize m hm cap e (by scalar_tac))
  intro r hr' c ec; have hc := hr' c ec
  have eq : real c = real a*real b := by rw [hc.eq]; simp [em,he,hi,hj,unit_add,real]; ring
  refine ⟨⟨hc.toCanonical,?_,?_⟩,eq⟩
  · obtain ⟨z,ez⟩ := ha.grid; obtain ⟨t,et⟩ := hb.grid
    exact ⟨z*t,by rw [eq,ez,et,Int.cast_mul,unit_add]; ring⟩
  · rw [eq,abs_mul,unit_add]; exact mul_lt_mul_of_nonneg ha.high hb.high (abs_nonneg _) (abs_nonneg _)

theorem upward_band {l h a b o} (ha : Band l h a) (pa : 0 ≤ real a)
    (r : Rounded (real a) rp.val .TowardPositiveInfinity (b,o)) : Band (l-30) (h+1) b := by
  have u := upper_of r pa
  have ub : real a ≤ real b := u.bound
  have pos := pa.trans ub
  have bd : Bounded b := u.bd
  by_cases z : real b = 0
  · exact ⟨bd.toCanonical,⟨0,by simp [z]⟩,by simpa [z] using unit_pos (h+1)⟩
  have len := length _ bd.mant bd.cap
  cases eq : Integer.bit_length b.mantissa <;> simp [eq] at len
  rename_i n
  have lower := Top.lower (a := b) (t := b.exponent.val+n.val) ⟨n.val,rfl,len⟩ (mt (real_zero b).mpr z)
  have err := (r.error _ len).1
  norm_num [rp_eq] at err
  have t := unit_mono.mpr (show b.exponent.val+n.val-30+2 ≤ b.exponent.val+n.val by omega)
  rw [unit_add _ 2,show unit 2 = 4 by norm_num [unit]] at t
  rw [abs_of_nonneg pos] at lower
  have le : real b < 2*real a := by linarith [le_abs_self (real b-real a)]
  have nz : real a ≠ 0 := by linarith
  have sm := real_upper (show precision b 30 from u.short)
  have lo := (unit_mono.mpr (ha.lower nz)).trans (abs_fit_exp (mt (real_zero a).mpr nz))
  rw [abs_of_nonneg pa] at lo; rw [abs_of_nonneg pos] at sm
  have grid := unit_mono.mp ((lo.trans ub).trans sm.le)
  refine ⟨bd.toCanonical,on_grid (by omega),?_⟩
  rw [abs_of_nonneg pos,unit_add,show unit 1 = 2 by simp [unit]]
  linarith [ha.high,le_abs_self (real a)]

structure Window (l h : ℤ) (x : ℝ) (b : B) : Prop extends Holds x b where
  centre : Band l h b.midpoint
  spread : Band l h b.radius

theorem pack_ball {l h a r x} (ha : Band l h a) (hr : Band l h r) (cap : h-l ≤ limit)
    (e : |x-real a| ≤ real r) : ball.Ball.new a r ⦃ success (Window (l-30) (h+1) x) ⦄ := by
  have p := (abs_nonneg _).trans e
  have ne := mt (real_lt r).mpr (_root_.not_lt.mpr p)
  have hu : ball.bounds.upper r ⦃ success (fun b => Upper (real r) b ∧ Band (l-30) (h+1) b) ⦄ := by
    unfold ball.bounds.upper
    take_ok (dyadic_round r hr.good (hr.bd cap).cap rp .TowardPositiveInfinity) with z hz
    obtain ⟨b,o⟩ := z; simp
    exact ⟨upper_of hz p,upward_band hr p hz⟩
  simp only [ball.Ball.new,dyadic.Dyadic.is_negative,negative_eq _ hr.good.mant,bind_ok,decide_eq_true_eq,ne,ite_false]
  take_ok hu with b hb
  simp only [spec_ok,success_ok]
  exact ⟨⟨ha.bd cap,hb.1.toRadius,e.trans hb.1.bound⟩,ha.mono (by omega) (by omega),hb.2⟩
end Verin.Verified.Exp
