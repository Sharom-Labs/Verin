module
public import Cedar.Verified.Ball.Ratio
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

theorem lower_product {x y a b d} (ha : Lower x a) (hb : Lower y b) (hd : Lower (real a * real b) d) :
    Lower (x*y) d := ⟨hd.toRadius,hd.positive,hd.bound.trans
      (mul_le_mul ha.bound hb.bound hb.pos (ha.pos.trans ha.bound))⟩

local macro "propagate " ha:ident hb:ident gap:ident hm:ident he:ident hn:ident num:ident run:ident hr:ident : tactic =>
  `(tactic| (
    apply spec_bind (magnitude_abs _ ($hb).mid); rintro u ⟨hu,eu⟩
    take_ok (lower_sub u _ hu ($hb).rad.bd (by rw [eu]; exact $gap)) with l hl
    have hlow := hl
    rw [eu] at hlow
    take_ok (lower_abs _ ($hb).mid (away $hb $gap).1) with v hv
    take_ok (lower_mul v l hv.toRadius hl.toRadius hv.positive hl.positive $run $hr) with d hd
    take_ok (upper_div _ d ($hn).toRadius hd.toRadius $run $hr) with q hq
    take_ok (upper_add _ q ($he).toRadius hq.toRadius) with r hres
    simp only [spec_ok,success_ok]
    exact quotient_finish $ha $hb $gap $hm $he $num (lower_product hv hlow hd) hres.toRadius
      ((add_le_add le_rfl hq.bound).trans hres.bound)))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 4096 in
theorem div_ball {x y : ℝ} {a b : B} (ha : Holds x a) (hb : Holds y b) (p : U64) (hp : p.val ≤ limit)
    (run : Exec) (hr : ready (some run)) :
    ball.arithmetic.Ball.divide a b p run ⦃ success (fun c => y ≠ 0 ∧ Holds (x/y) c) ⦄ := by
  rw [ball.arithmetic.Ball.divide]
  rw [is_zero hb.mid,bind_ok]
  by_cases bz : decide (real b.midpoint = 0) = true
  · rw [ite_eq_left bz]; simp only [decide_eq_true_eq] at bz
    have z : |real b.midpoint| ≤ real b.radius := by rw [bz,abs_zero]; exact hb.rad.pos
    rw [is_zero hb.rad.bd,bind_ok]
    by_cases rb : decide (real b.radius = 0) = true
    · rw [ite_eq_left rb]; simp
    rw [ite_eq_right rb,zero_test_eq hb,bind_ok,ite_eq_left (decide_eq_true z)]; simp
  rw [ite_eq_right bz,zero_test_eq hb,bind_ok]
  by_cases nz : decide (|real b.midpoint| ≤ real b.radius) = true
  · rw [ite_eq_left nz]; simp
  rw [ite_eq_right nz]; have gap : real b.radius < |real b.midpoint| := by simpa using nz
  have yn := (away hb gap).2.2
  rw [show (fun c => y ≠ 0 ∧ Holds (x/y) c) = Holds (x/y) by funext c; simp [yn]]
  take_ok (div_round _ _ ha.mid hb.mid p hp .Nearest run hr) with z hz
  obtain ⟨m,o⟩ := z; simp
  take_ok (rounding_bound hz hp) with err he
  have hm : Bounded m := hz.bounded hp
  have er : Upper |real m-real a.midpoint/real b.midpoint| err := he
  rw [is_zero ha.rad.bd,bind_ok]
  by_cases az : real a.radius = 0 <;> by_cases bz : real b.radius = 0 <;>
    simp only [is_zero hb.rad.bd,bind_ok,decide_eq_true_eq,az,bz,ite_true,ite_false]
  · simp only [spec_ok,success_ok]; refine ⟨hm,er.toRadius,?_⟩
    have ax := ha.mem; have by' := hb.mem
    simp [contains,az,bz,sub_eq_zero] at ax by'
    simp only [contains,ax,by',abs_sub_comm _ (real m)]; exact er.bound
  · take_ok (upper_abs _ ha.mid) with u hu
    take_ok (upper_mul _ _ hu.toRadius hb.rad run hr) with n hn
    have num : |real a.midpoint| * real b.radius + |real b.midpoint| * real a.radius ≤ real n := by
      rw [az,mul_zero,add_zero]; exact (mul_le_mul_of_nonneg_right hu.bound hb.rad.pos).trans hn.bound
    propagate ha hb gap hm er hn num run hr
  · take_ok (upper_abs _ hb.mid) with v hv
    take_ok (upper_mul _ _ hv.toRadius ha.rad run hr) with t ht
    take_ok (upper_add _ _ radius_zero ht.toRadius) with n hn
    have num : |real a.midpoint| * real b.radius + |real b.midpoint| * real a.radius ≤ real n := by
      rw [bz,mul_zero]; have e := hn.bound; rw [zero_val] at e
      exact (add_le_add le_rfl ((mul_le_mul_of_nonneg_right hv.bound ha.rad.pos).trans ht.bound)).trans e
    propagate ha hb gap hm er hn num run hr
  · take_ok (upper_abs _ ha.mid) with u hu
    take_ok (upper_mul _ _ hu.toRadius hb.rad run hr) with s hs
    take_ok (upper_abs _ hb.mid) with v hv
    take_ok (upper_mul _ _ hv.toRadius ha.rad run hr) with t ht
    take_ok (upper_add _ _ hs.toRadius ht.toRadius) with n hn
    have num := (add_le_add ((mul_le_mul_of_nonneg_right hu.bound hb.rad.pos).trans hs.bound)
      ((mul_le_mul_of_nonneg_right hv.bound ha.rad.pos).trans ht.bound)).trans hn.bound
    propagate ha hb gap hm er hn num run hr
end Cedar.Verified.Enclosure
