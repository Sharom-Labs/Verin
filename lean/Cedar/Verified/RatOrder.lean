module
public import Cedar.Verified.RatSum
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer rational
namespace Cedar.Verified

theorem sign_order (a b : Int) (ne : a.sign ≠ b.sign) : compare a.sign b.sign = compare a b := by
  have signs (x : Int) : (x < 0 ∧ x.sign = -1) ∨ (x = 0 ∧ x.sign = 0) ∨ (0 < x ∧ x.sign = 1) := by
    rcases _root_.lt_trichotomy x 0 with neg|eq|pos
    · exact Or.inl ⟨neg,Int.sign_eq_neg_one_of_neg neg⟩
    · simp [eq]
    · exact Or.inr (Or.inr ⟨pos,Int.sign_eq_one_of_pos pos⟩)
  have := signs a; have := signs b
  apply compare_transfer <;> omega

theorem cross_lt (x y : Rational) (hx : Normal x) (hy : Normal y) :
    value x.numerator * value y.denominator < value y.numerator * value x.denominator ↔
      ratValue x < ratValue y := by
  rw [ratValue,ratValue,div_lt_div_iff₀ (Int.cast_pos.mpr hx.pos) (Int.cast_pos.mpr hy.pos),
    ← Int.cast_mul,← Int.cast_mul,Int.cast_lt]

@[step] theorem rational_cmp_spec (x y : Rational) (hx : Normal x) (hy : Normal y)
    (room : width x + width y < Usize.max) : Rational.Insts.CoreCmpOrd.cmp x y
    ⦃ o => o = compare (ratValue x) (ratValue y) ⦄ := by
  rw [← compare_transfer (cross_lt x y hx hy) (cross_lt y x hy hx)]
  unfold Rational.Insts.CoreCmpOrd.cmp
  apply spec_bind (signum_spec _ hx.num)
  intro s hs
  apply spec_bind (signum_spec _ hy.num)
  intro t ht
  split
  · have ne : s.val ≠ t.val := by scalar_tac
    simp only [spec_ok,core.cmp.impls.OrdI32.cmp]
    have h := sign_order (value x.numerator * value y.denominator) (value y.numerator * value x.denominator)
    rw [Int.sign_mul,Int.sign_mul,Int.sign_eq_one_of_pos hx.pos,Int.sign_eq_one_of_pos hy.pos,
      Int.mul_one,Int.mul_one,← hs,← ht] at h
    exact h ne
  apply spec_bind (integer_equal x.denominator y.denominator)
  intro b hb
  split
  · rename_i same
    rw [hb.mp same,compare_transfer (Int.mul_lt_mul_right hy.pos) (Int.mul_lt_mul_right hy.pos)]
    exact cmp_spec _ _ hx.num hy.num
  unfold width at room
  apply spec_bind (fullMultiplication _ _ none hx.num hy.den rfl (by omega))
  rintro _ ⟨u,rfl,hu,eu⟩
  apply spec_bind (fullMultiplication _ _ none hy.num hx.den rfl (by omega))
  rintro _ ⟨v,rfl,hv,ev⟩
  rw [← eu,← ev]; exact cmp_spec u v hu hv

@[step] theorem rational_partial_cmp_spec (x y : Rational) (hx : Normal x) (hy : Normal y)
    (room : width x + width y < Usize.max) : Rational.Insts.CoreCmpPartialOrdRational.partial_cmp x y
    ⦃ o => o = some (compare (ratValue x) (ratValue y)) ⦄ := by
  unfold Rational.Insts.CoreCmpPartialOrdRational.partial_cmp
  apply spec_bind (rational_cmp_spec x y hx hy room)
  rintro _ rfl; simp

def third : Rational := ⟨⟨.Small 1#i64⟩,⟨.Small 3#i64⟩⟩
theorem third_normal : Normal third := ⟨trivial,trivial,by simp [third,value],isCoprime_one_left⟩

example : Rational.Insts.CoreCmpOrd.cmp third half ⦃ o => o = .lt ⦄ := by
  apply spec_mono (rational_cmp_spec _ _ third_normal half_normal (by simp [width,limbs,half,third]; scalar_tac))
  rintro _ rfl; apply compare_lt_iff_lt.mpr; norm_num [ratValue,third,half,value]

example : Rational.Insts.CoreCmpPartialOrdRational.partial_cmp half half ⦃ o => o = some .eq ⦄ := by
  simpa using rational_partial_cmp_spec _ _ half_normal half_normal (by have := half_room.1; omega)

end Cedar.Verified
