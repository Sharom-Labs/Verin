module
public import Cedar.Verified.Ball.ExactRat
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

open rational

theorem scaled_rat (s : Scaled) (hs : valid s.mantissa) (n : Nat) (pn : 0 < n) (sz : n ≤ 30*limit)
    (fit : (value s.mantissa).natAbs < 2^n) (fe : |s.exponent.val| ≤ n) :
    Scaled.to_rational s ⦃ r => Fits r (2*n+1) ∧ (ratValue r:ℝ) = scaledValue s ⦄ := by
  have lim := limit_eq.le; have lp : 2 ≤ limit := by rw [limit_eq]; decide
  have cap := cap_of hs fit (capacity (by omega)); have rx := has_room (x := s.mantissa) (by have := cap.1; omega)
  rw [abs_le] at fe
  unfold Scaled.to_rational
  by_cases z : value s.mantissa = 0
  · rw [trailing_zero _ hs z,bind_ok,bits.Integer.shift_right_toward_zero,ite_eq_left rfl,integer_clone,bind_ok]
    wide_cast i hi; step as ⟨f,hf⟩
    rw [zero_eq _ hs,bind_ok,ite_eq_left (decide_eq_true z),rat_zero]
    simp only [spec_ok]
    exact ⟨⟨zero_normal.1,Nat.two_pow_pos _,show 1 < 2^(2*n+1) from one_lt_pow₀ (by decide) (by omega)⟩,
      by rw [zero_normal.2,scaledValue,z]; simp⟩
  apply spec_bind (trailing _ hs cap z); intro j hj
  have lj := twos_lt hj fit
  apply spec_bind (truncate_strip _ hs rx j hj); rintro m ⟨hm,odd,eq⟩
  have nz : value m ≠ 0 := by omega
  have eqn : (value s.mantissa).natAbs = (value m).natAbs * 2^j.val := by
    rw [eq,Int.natAbs_mul,Int.natAbs_pow]; rfl
  have lower := Nat.le_mul_of_pos_right (value m).natAbs (Nat.two_pow_pos j.val)
  have fm : (value m).natAbs < 2^(2*n+1) := Nat.lt_of_lt_of_le (show (value m).natAbs < 2^n by omega)
    (Nat.pow_le_pow_right (by decide) (by omega))
  wide_cast i hi; step as ⟨f,hf⟩
  rw [zero_eq _ hm,bind_ok,ite_eq_right (by simpa)]
  have ve : scaledValue s = value m * unit f.val := by
    rw [scaledValue,eq,hf,hi,unit_add,unit_nat]; push_cast; ring
  rw [ve]; split
  · apply spec_bind (IScalar.hcast_inBounds_spec .U64 f (by scalar_tac)); intro k hk
    apply positive_fraction m hm f (by omega) nz fm k hk
    suffices (value m).natAbs * 2^k.val * 2^j.val < 2^(2*n+1)*2^j.val from Nat.lt_of_mul_lt_mul_right this
    rw [Nat.mul_right_comm,← eqn,← pow_add]
    exact (Nat.mul_lt_mul_of_pos_right fit (Nat.two_pow_pos k.val)).trans_le
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  · simp only [Integer.ONE,Integer.small,bind_ok]
    step as ⟨g,hg⟩
    apply spec_bind (IScalar.hcast_inBounds_spec .U64 g (by scalar_tac)); intro k hk
    exact negative_fraction m hm odd f (by omega) fm k (by omega) (by omega)

theorem to_rat (a : D) (ha : Bounded a) (fe : |a.exponent.val| ≤ 3*(limit:ℤ)) :
    dyadic.Dyadic.to_rational a ⦃ r => Fits r (2*(3*limit)+1) ∧ (ratValue r:ℝ) = real a ⦄ := by
  simp only [dyadic.Dyadic.to_rational,of_eq,bind_ok]
  have h := scaled_rat (widen a) ha.mant (3*limit) (by rw [limit_eq]; decide) (by omega)
    (ha.fit.mono (by omega)) (by rw [widen_exp]; omega)
  simpa only [widen_real] using h
end Cedar.Verified.Enclosure
