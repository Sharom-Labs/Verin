module
public import Cedar.Verified.Ball.Deviation
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

open rational

theorem rational_ball (a : Rational) (ha : Fits a limit) (p : U64) (hp : p.val ≤ limit)
    (run : Exec) (hr : ready (some run)) : ball.Ball.from_rational a p run
    ⦃ success (Holds (ratValue a)) ⦄ := by
  unfold ball.Ball.from_rational
  take_ok (from_rat a (ha.mono (by omega)) p hp .Nearest run hr) with z hz
  obtain ⟨m,o⟩ := z; simp [equal_dir]
  have hm : Bounded m := hz.bounded hp
  split
  · rename_i eq; subst o; have e : real m = ratValue a := hz.cmp
    apply spec_bind (point m hm); intro v hv; simp only [spec_ok,success_ok]; rwa [e] at hv
  rename_i ne
  have range := exp_range hz hp ne (rat_size ha)
  apply spec_bind (to_rat m hm (by rw [abs_le]; omega)); rintro b ⟨hb,eb⟩
  have cap : workspace (width b+width a+1) := by
    have := space; have := limit_eq; have := ha.width_le; have := hb.width_le; unfold workspace; omega
  apply spec_bind (rational_subtract_spec b a hb.toNormal ha.toNormal cap run hr)
  rintro _ ⟨r,rfl,nr,er⟩; simp
  apply spec_bind (rat_abs r (deviation hb ha nr er)); rintro t ⟨ht,et⟩
  take_ok (from_rat t (ht.mono (by have := limit_eq; omega)) rp rp_le .TowardPositiveInfinity run hr) with w hw
  have e : (ratValue t:ℝ) = |(ratValue a:ℝ) - real m| := by rw [et,er,Rat.cast_sub,eb,abs_sub_comm]
  rw [e] at hw; obtain ⟨d,j⟩ := w
  have u := upper_of hw (abs_nonneg _)
  simp; exact ⟨hm,u.toRadius,u.bound⟩
end Cedar.Verified.Enclosure
