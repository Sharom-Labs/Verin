module
public import Cedar.Verified.Ball.SquareRoot
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

theorem trailing_zero (x : Integer) (hx : valid x) (z : value x = 0) :
    bits.Integer.trailing_zero_bits x = ok 0#u64 := by
  have r : room x := by rw [integer_unique (b := ⟨.Small 0#i64⟩) hx trivial z]; trivial
  have h := words_spec _ hx r
  unfold bits.Integer.trailing_zero_bits
  cases e : Integer.words x scratch <;> simp [e] at h
  rename_i p; obtain ⟨a,w⟩ := p; simp only at h
  have l := length_bound (n := 0) h.1 (by rw [h.2.2,z]; decide)
  have empty : a.val = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [bind_ok]; simp [magnitude.bits.trailing_zeros,magnitude.bits.trailing_zeros_loop]
  rw [loop.eq_1]; simp [magnitude.bits.trailing_zeros_loop.body,empty]

theorem truncate_strip (x : Integer) (hx : valid x) (rx : room x) (k : U64)
    (t : twos (value x).natAbs k.val) : bits.Integer.shift_right_toward_zero x k
    ⦃ z => valid z ∧ (value z).natAbs % 2 = 1 ∧ value x = value z * 2^k.val ⦄ := by
  have h := strip x hx rx k t
  split at h
  · rename_i e; rw [bits.Integer.shift_right_toward_zero,ite_eq_left e,integer_clone]; exact h
  · exact h

theorem from_integer (x : Integer) (hx : valid x) {n : Nat} (hn : n ≤ 8*limit)
    (fit : (value x).natAbs < 2^n) : dyadic.Dyadic.from_integer x
    ⦃ d => Canonical d ∧ precision d n ∧ real d = value x ∧ 0 ≤ d.exponent.val ∧ d.exponent.val ≤ n ⦄ := by
  have cap := cap_of hx fit (capacity (by omega))
  have lim := limit_eq.le; have rx := has_room (x := x) (by have := cap.1; omega)
  unfold dyadic.Dyadic.from_integer
  by_cases z : value x = 0
  · rw [trailing_zero x hx z,bind_ok,bits.Integer.shift_right_toward_zero,ite_eq_left rfl,integer_clone,bind_ok,
      zero_eq x hx,bind_ok,ite_eq_left (decide_eq_true z)]
    simp only [spec_ok]; exact ⟨⟨hx,.inl ⟨z,rfl⟩⟩,fit,by simp [real,z],by simp⟩
  apply spec_bind (trailing _ hx cap z); intro k hk
  have kn := twos_lt hk fit
  apply spec_bind (truncate_strip _ hx rx k hk); rintro m ⟨hm,odd,eq⟩
  rw [zero_eq x hx,bind_ok,ite_eq_right (by simpa)]
  apply spec_bind (UScalar.hcast_inBounds_spec .I64 k (by scalar_tac)); intro f hf
  have t := normalized_of x m 0 k f (by omega) hm odd eq
  simp only [spec_ok]; exact ⟨t.toCanonical,t.size.trans_lt fit,by simpa [unit] using t.eq,by omega,by omega⟩

theorem new_ball {x : ℝ} (a r : D) (ha : Bounded a) (hr : Bounded r) (mem : |x-real a| ≤ real r) :
    ball.Ball.new a r ⦃ success (Holds x) ⦄ := by
  have p := (abs_nonneg _).trans mem
  have e := mt (real_lt r).mpr (_root_.not_lt.mpr p)
  simp only [ball.Ball.new,dyadic.Dyadic.is_negative,negative_eq _ hr.mant,bind_ok,decide_eq_true_eq,e,ite_false]
  take_ok (upper_round _ hr p) with s hs
  simp only [spec_ok,success_ok]; exact ⟨ha,hs.toRadius,mem.trans hs.bound⟩

theorem equal_dir (o : Ordering) : magnitude.is_equal o = ok (decide (o = .eq)) := by cases o <;> rfl
end Cedar.Verified.Enclosure
