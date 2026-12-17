module
public import Cedar.Verified.Ball.Radius
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

/-- A valid ball, with the midpoint fitting the working budget, enclosing x. -/
structure Holds (x : ℝ) (a : B) : Prop where
  mid : Bounded a.midpoint
  rad : Radius a.radius
  mem : contains a x

theorem Holds.valid {x a} (h : Holds x a) : BallValid a :=
  ⟨h.mid.toCanonical,h.rad.toCanonical,h.rad.pos,h.rad.short⟩

theorem BallValid.holds {a x} (h : BallValid a) (fit : precision a.midpoint limit)
    (mem : contains a x) : Holds x a := ⟨⟨h.mid,fit⟩,⟨h.rad,h.short,h.nonneg⟩,mem⟩

theorem point (d : D) (hd : Bounded d) : ball.Ball.from_dyadic d ⦃ Holds (real d) ⦄ := by
  simp only [ball.Ball.from_dyadic,zero_def,bind_ok,spec_ok]
  exact ⟨hd,radius_zero,by simp [contains]⟩

theorem negative_ball {x : ℝ} {a : B} (ha : Holds x a) : ball.Ball.negate a ⦃ Holds (-x) ⦄ := by
  unfold ball.Ball.negate; apply spec_bind (negate _ ha.mid); rintro m ⟨hm,e⟩
  simp only [clone_eq,bind_ok,spec_ok]; refine ⟨hm,ha.rad,?_⟩
  simp only [contains,e,neg_sub_neg,abs_sub_comm (real a.midpoint) x]; exact ha.mem

theorem add_ball {x y : ℝ} {a b : B} (ha : Holds x a) (hb : Holds y b) (p : U64) (hp : p.val ≤ limit) :
    ball.arithmetic.Ball.add a b p ⦃ success (Holds (x+y)) ⦄ := by
  unfold ball.arithmetic.Ball.add
  take_ok (add_round _ _ ha.mid hb.mid p hp .Nearest) with z hz
  obtain ⟨m,o⟩ := z; simp
  take_ok (rounding_bound hz hp) with err he
  take_ok (upper_add _ _ ha.rad hb.rad) with s hs
  take_ok (upper_add _ _ hs.toRadius he.toRadius) with r hr
  simp only [spec_ok,success_ok]
  refine ⟨hz.bounded hp,hr.toRadius,?_⟩
  have a1 := abs_le.mp ha.mem; have b1 := abs_le.mp hb.mem
  have e := abs_le.mp he.bound; have l := hs.bound; have u := hr.bound
  simp only [contains,abs_le]; constructor <;> linarith

theorem sub_ball {x y : ℝ} {a b : B} (ha : Holds x a) (hb : Holds y b) (p : U64) (hp : p.val ≤ limit) :
    ball.arithmetic.Ball.subtract a b p ⦃ success (Holds (x-y)) ⦄ := by
  unfold ball.arithmetic.Ball.subtract; apply spec_bind (negative_ball hb); intro t ht
  rw [sub_eq_add_neg]; exact add_ball ha ht p hp
end Cedar.Verified.Enclosure
