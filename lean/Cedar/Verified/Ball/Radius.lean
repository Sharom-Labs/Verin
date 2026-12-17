module
public import Cedar.Verified.Ball.Add
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

open ball.bounds

/-- Bind a successful Rust result; the extracted `?` propagates Err. -/
macro "take_ok " h:term " with " v:ident hv:ident : tactic =>
  `(tactic| (apply spec_bind $h; intro r $hv; cases r
             case Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
               core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
             rename_i $v:ident
             replace $hv := success_ok.mp $hv
             simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]))

abbrev B := ball.Ball
abbrev rp := ball.RADIUS_PRECISION

theorem rp_eq : rp.val = 30 := by unfold rp ball.RADIUS_PRECISION; rfl
theorem rp_le : rp.val ≤ limit := by rw [rp_eq,limit_eq]; decide

structure Radius (r : D) : Prop extends Canonical r where
  short : precision r 30
  pos : 0 ≤ real r

structure Upper (x : ℝ) (r : D) : Prop extends Radius r where
  bound : x ≤ real r

theorem Radius.bd {r : D} (h : Radius r) : Bounded r :=
  ⟨h.toCanonical,h.short.mono (by rw [limit_eq]; decide)⟩

theorem upper_of {x : ℝ} {z : D × Ordering} (h : Rounded x rp.val .TowardPositiveInfinity z)
    (pos : 0 ≤ x) : Upper x z.1 := by
  have le := h.upper (h.bounded rp_le).cap
  exact ⟨⟨h.good,by rw [← rp_eq]; exact h.short,pos.trans le⟩,le⟩

theorem upper_round (a : D) (ha : Bounded a) (pos : 0 ≤ real a) :
    upper a ⦃ success (Upper (real a)) ⦄ := by
  unfold upper
  take_ok (dyadic_round a ha.toCanonical ha.cap rp .TowardPositiveInfinity) with z hz
  cases z; simp [success]; exact upper_of hz pos

theorem upper_abs (a : D) (ha : Bounded a) :
    magnitude_upper a ⦃ success (Upper |real a|) ⦄ := by
  unfold magnitude_upper
  apply spec_bind (magnitude_abs a ha); rintro m ⟨hm,em⟩
  rw [← em]; exact upper_round m hm (by rw [em]; exact abs_nonneg _)

theorem upper_add (a b : D) (ha : Radius a) (hb : Radius b) :
    add_upper a b ⦃ success (Upper (real a+real b)) ⦄ := by
  unfold add_upper
  take_ok (add_round a b ha.bd hb.bd rp rp_le .TowardPositiveInfinity) with z hz
  cases z; simp [success]; exact upper_of hz (add_nonneg ha.pos hb.pos)

theorem upper_mul (a b : D) (ha : Radius a) (hb : Radius b) (run : Exec) (hr : ready (some run)) :
    multiply_upper a b run ⦃ success (Upper (real a*real b)) ⦄ := by
  unfold multiply_upper
  take_ok (product_round a b ha.bd hb.bd rp .TowardPositiveInfinity run hr) with z hz
  cases z; simp [success]; exact upper_of hz (mul_nonneg ha.pos hb.pos)

theorem radius_zero : Radius zero := ⟨zero_good,zero_short _,by simp⟩

theorem power_unit (e : I64) : dyadic.Dyadic.power_of_two e ⦃ d => Radius d ∧ real d = unit e.val ⦄ := by
  simp only [dyadic.Dyadic.power_of_two,Integer.ONE,Integer.small,bind_ok,spec_ok]
  have val : real ⟨⟨.Small 1#i64⟩,e⟩ = unit e.val := by simp [real,value]
  exact ⟨⟨⟨trivial,.inr rfl⟩,by simp [precision,value],by rw [val]; exact (unit_pos _).le⟩,val⟩

theorem rounding_bound {x : ℝ} {p : U64} {m : Rounding} {z : D × Ordering}
    (h : Rounded x p.val m z) (hp : p.val ≤ limit) :
    rounding_error z.1 z.2 p ⦃ success (Upper |real z.1-x|) ⦄ := by
  have hb := h.bounded hp
  obtain ⟨d,o⟩ := z; simp only at hb ⊢
  cases o with
  | eq =>
    have e : real d = x := h.cmp
    simp only [rounding_error,zero_def,bind_ok,spec_ok,success_ok]
    exact ⟨radius_zero,by simp [e]⟩
  | _ =>
    simp only [rounding_error,dyadic.Dyadic.impl.mantissa,dyadic.Dyadic.impl.exponent,bind_ok]
    apply spec_bind (IScalar.cast_inBounds_spec .I128 d.exponent (by scalar_tac)); intro i hi
    apply spec_bind (length _ hb.mant hb.cap); intro b sb
    apply spec_bind (UScalar.hcast_inBounds_spec .I128 b (by scalar_tac)); intro j hj
    step as ⟨k,hk⟩
    apply spec_bind (UScalar.hcast_inBounds_spec .I128 p (by scalar_tac)); intro l hl
    step as ⟨e,he⟩; step as ⟨lo,hlo⟩
    have low : lo.val = -9223372036854775808 := by rw [hlo]; rfl
    split
    · simp
    step as ⟨up,hu⟩
    have high : up.val = 9223372036854775807 := by rw [hu]; rfl
    split
    · simp
    apply spec_bind (IScalar.cast_inBounds_spec .I64 e (by scalar_tac)); intro f hf
    apply spec_bind (power_unit f); rintro r ⟨hr,er⟩
    simp only [spec_ok,success_ok]
    exact ⟨hr,by rw [er,show f.val = d.exponent.val+b.val-p.val by omega]; exact (h.error b.val sb).1.le⟩
end Cedar.Verified.Enclosure
