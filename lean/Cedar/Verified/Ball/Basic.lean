module
public import Cedar.Verified.Ball.Left
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

/-- Sufficient resource envelope for compositional bounds, also on 32-bit targets.
    The underlying rounding theorem only needs workspace for the actual operand. -/
@[irreducible] def limit : Nat := 2^24

theorem limit_eq : limit = 16777216 := by unfold limit; rfl

theorem space : 128*limit + 10 < Usize.max := by rw [limit_eq]; scalar_tac

theorem capacity {n : Nat} (h : n ≤ 64*limit) : budget n := by
  have := space; have := limit_eq; unfold budget; omega

structure Bounded (d : D) : Prop extends Canonical d where
  fit : precision d limit

theorem bits_le {x : Integer} {n : Nat} (hx : valid x) (h : (value x).natAbs < 2^n) : limbs x ≤ n :=
  limbs_le hx (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

theorem Bounded.cap {d : D} (h : Bounded d) : workspace (limbs d.mantissa) :=
  cap_of h.mant h.fit (capacity (by omega))

theorem Bounded.size {d : D} (h : Bounded d) : limbs d.mantissa ≤ limit := bits_le h.mant h.fit

theorem precision.mono {d : D} {n m : Nat} (h : precision d n) (le : n ≤ m) : precision d m :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) le)

theorem Rounded.bounded {x p m z} (h : Rounded x p m z) (le : p ≤ limit) : Bounded z.1 :=
  ⟨h.good,h.short.mono le⟩

@[simp] theorem zero_bound : Bounded zero := ⟨zero_good,zero_short _⟩

theorem bounded_same {x : D} (hx : Bounded x) {m : Integer} (hm : valid m)
    (e : (value m).natAbs = (value x.mantissa).natAbs) : Bounded ⟨m,x.exponent⟩ := by
  refine ⟨⟨hm,?_⟩,by simpa only [precision,e] using hx.fit⟩
  rcases hx.reduced with ⟨z,f⟩|o
  · exact .inl ⟨show value m = 0 by omega,f⟩
  · exact .inr (e.symm ▸ o : (value m).natAbs%2 = 1)

theorem negate (x : D) (hx : Bounded x) : dyadic.Dyadic.negate x
    ⦃ y => Bounded y ∧ real y = -real x ⦄ := by
  unfold dyadic.Dyadic.negate; apply spec_bind (negate_spec _ hx.mant)
  rintro m ⟨hm,em⟩; simp only [spec_ok]
  exact ⟨bounded_same hx hm (by simp [em]),by simp [real,em]⟩

theorem absolute (x : Integer) (hx : valid x) : Integer.abs x
    ⦃ y => valid y ∧ value y = |value x| ⦄ := by
  simp only [Integer.abs,negative_eq x hx,bind_ok,decide_eq_true_eq,integer_clone]
  split
  · rw [abs_of_neg (by assumption)]; exact negate_spec x hx
  · rw [abs_of_nonneg (by omega)]; simp [hx]

theorem magnitude_abs (x : D) (hx : Bounded x) : dyadic.Dyadic.abs x
    ⦃ y => Bounded y ∧ real y = |real x| ⦄ := by
  unfold dyadic.Dyadic.abs; apply spec_bind (absolute _ hx.mant)
  rintro m ⟨hm,em⟩; simp only [spec_ok]
  exact ⟨bounded_same hx hm (by rw [em]; rcases le_total 0 (value x.mantissa) with h|h; rw [abs_of_nonneg h]; rw [abs_of_nonpos h,Int.natAbs_neg]),by simp [real,em,abs_mul,abs_of_pos (unit_pos _)]⟩

abbrev Exec := cedar_execution.run.Run

theorem product_round (a b : D) (ha : Bounded a) (hb : Bounded b)
    (p : U64) (mode : Rounding) (run : Exec) (hr : ready (some run)) :
    rounded.Dyadic.multiply_rounded a b p mode run ⦃ success (Rounded (real a * real b) p.val mode) ⦄ := by
  have := space; have la := ha.size; have lb := hb.size
  simp only [rounded.Dyadic.multiply_rounded,dyadic.Dyadic.impl.mantissa,dyadic.Dyadic.impl.exponent,bind_ok]
  split
  · simp
  apply spec_bind (multiply_spec _ _ ha.mant hb.mant run hr (by omega))
  rintro _ ⟨m,rfl,hm,em⟩; simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  apply spec_bind (IScalar.cast_inBounds_spec .I128 a.exponent (by scalar_tac)); intro i hi
  apply spec_bind (IScalar.cast_inBounds_spec .I128 b.exponent (by scalar_tac)); intro j hj
  step as ⟨e,he⟩
  have lm := product_limbs hm em
  have cap : workspace (limbs m) := by have := limit_eq; unfold workspace; omega
  apply scaled_round _ hm cap (by simp only; scalar_tac)
  simp only [em,he,hi,hj]
  convert exact_input (value a.mantissa * value b.mantissa) (a.exponent.val+b.exponent.val) p.val using 1
  simp [real,unit_add]; ring
end Cedar.Verified.Enclosure
