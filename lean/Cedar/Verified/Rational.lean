module
public import Cedar.Verified.Predicates
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer rational
namespace Cedar.Verified

structure Normal (r : Rational) : Prop where
  num : valid r.numerator
  den : valid r.denominator
  pos : 0 < value r.denominator
  cop : IsCoprime (value r.numerator) (value r.denominator)

theorem Normal.zero {r : Rational} (h : Normal r) (eq : value r.numerator = 0) :
    value r.denominator = 1 := by
  have g := Int.isCoprime_iff_gcd_eq_one.mp h.cop
  rw [eq,Int.gcd_zero_left] at g; have := h.pos; omega

def ratValue (r : Rational) : ℚ := (value r.numerator : ℚ) / value r.denominator

def represents (t : ℚ) (r : Rational) := Normal r ∧ ratValue r = t

def ratResult {E : Type} (t : ℚ) (out : core.result.Result Rational E) :=
  ∃ r, out = .Ok r ∧ represents t r

def width (r : Rational) := max (limbs r.numerator) (limbs r.denominator)

theorem Normal.nonzero {r : Rational} (h : Normal r) : (value r.denominator : ℚ) ≠ 0 := by
  exact_mod_cast h.pos.ne'

theorem Normal.zero_iff {r : Rational} (h : Normal r) : ratValue r = 0 ↔ value r.numerator = 0 := by
  simp [ratValue,div_eq_zero_iff,h.nonzero]

theorem rat_zero : Rational.ZERO = ok ⟨⟨.Small 0#i64⟩,⟨.Small 1#i64⟩⟩ := by
  simp [Rational.ZERO,Integer.ZERO,Integer.ONE,Integer.small]

theorem from_integer_normal (x : Integer) (hx : valid x) :
    represents (value x) ⟨x,⟨.Small 1#i64⟩⟩ := by
  refine ⟨⟨hx,trivial,by simp [value],?_⟩,?_⟩
  · change IsCoprime (value x) (1 : Int); exact isCoprime_one_right
  · change (value x : ℚ) / ((1 : Int) : ℚ) = _; simp

theorem zero_normal : represents 0 ⟨⟨.Small 0#i64⟩,⟨.Small 1#i64⟩⟩ := by
  simpa only [show ((value ⟨.Small 0#i64⟩ : Int) : ℚ) = 0 by simp [value]] using
    from_integer_normal ⟨.Small 0#i64⟩ trivial

@[step] theorem rational_zero_spec : Rational.ZERO ⦃ represents 0 ⦄ := by
  rw [rat_zero]; simp only [spec_ok]; exact zero_normal

@[step] theorem rational_one_spec : Rational.ONE ⦃ represents 1 ⦄ := by
  simp [Rational.ONE,Integer.ONE,Integer.small]
  simpa only [show ((value ⟨.Small 1#i64⟩ : Int) : ℚ) = 1 by simp [value]] using
    from_integer_normal ⟨.Small 1#i64⟩ trivial

@[step] theorem from_integer_spec (x : Integer) (hx : valid x) :
    Rational.from_integer x ⦃ represents (value x) ⦄ := by
  simpa [Rational.from_integer,Integer.ONE,Integer.small] using from_integer_normal x hx

theorem is_integer_eq (x : Rational) (hx : Normal x) : Rational.is_integer x =
    ok (decide (value x.denominator = 1)) := by
  simp [Rational.is_integer,Integer.ONE,Integer.small,one_eq _ hx.den]

@[step] theorem rational_negate_spec (r : Rational) (hr : Normal r) :
    Rational.negate r ⦃ s => represents (-ratValue r) s ∧ width s ≤ width r ⦄ := by
  unfold Rational.negate
  apply spec_bind (negate_spec _ hr.num)
  rintro n ⟨hn,en⟩
  rw [integer_clone]; simp
  have le := limbs_mono (y := r.numerator) hn (by rw [en,Int.natAbs_neg])
  refine ⟨⟨⟨hn,hr.den,hr.pos,?_⟩,?_⟩,by simp [width]; omega⟩
  · rw [en]; exact hr.cop.neg_left
  · simp [ratValue,en,neg_div]

@[step] theorem reciprocal_zero (r : Rational) (hr : Normal r) (zero : ratValue r = 0) :
    Rational.reciprocal r ⦃ out => out = .Err .DivisionByZero ⦄ := by
  simp [Rational.reciprocal,zero_eq _ hr.num,hr.zero_iff.mp zero]

@[step] theorem reciprocal_spec (r : Rational) (hr : Normal r) (nz : ratValue r ≠ 0) :
    Rational.reciprocal r ⦃ out => ∃ s, out = .Ok s ∧ represents (ratValue r)⁻¹ s ∧ width s ≤ width r ⦄ := by
  have nn := mt hr.zero_iff.mpr nz
  simp [Rational.reciprocal,zero_eq _ hr.num,nn,negative_eq _ hr.num,integer_clone]
  split
  · apply spec_bind (negate_spec _ hr.den)
    rintro n ⟨hn,en⟩
    apply spec_bind (negate_spec _ hr.num)
    rintro d ⟨hd,ed⟩
    have := limbs_mono (y := r.denominator) hn (by rw [en,Int.natAbs_neg])
    have := limbs_mono (y := r.numerator) hd (by rw [ed,Int.natAbs_neg])
    simp only [spec_ok]
    refine ⟨_,rfl,⟨⟨hn,hd,by simp [ed]; omega,?_⟩,?_⟩,by simp [width]; omega⟩
    · rw [en,ed]; exact hr.cop.symm.neg_left.neg_right
    · simp [ratValue,en,ed]
  · simp
    refine ⟨⟨⟨hr.den,hr.num,by change 0 < value r.numerator; omega,hr.cop.symm⟩,?_⟩,?_⟩
    · simp [ratValue]
    · simp [width]; omega

def half : Rational := ⟨⟨.Small 1#i64⟩,⟨.Small 2#i64⟩⟩

theorem half_normal : Normal half := by
  exact ⟨trivial,trivial,by simp [half,value],isCoprime_one_left⟩

theorem half_value : ratValue half = 1/2 := by simp [ratValue,half,value]

example : Rational.ZERO ⦃ represents 0 ⦄ := rational_zero_spec
example : Rational.ONE ⦃ represents 1 ⦄ := rational_one_spec
example : Rational.from_integer big ⦃ represents (value big) ⦄ := from_integer_spec big big_valid
example : Rational.negate half ⦃ represents (-(1/2)) ⦄ := by
  apply spec_mono (rational_negate_spec half half_normal)
  rintro _ ⟨h,_⟩; rwa [half_value] at h
example : Rational.reciprocal half ⦃ ratResult 2 ⦄ := by
  apply spec_mono (reciprocal_spec half half_normal (by rw [half_value]; norm_num))
  rintro _ ⟨s,rfl,h,_⟩; exact ⟨s,rfl,by simpa [half_value] using h⟩
example : Rational.reciprocal ⟨⟨.Small 0#i64⟩,⟨.Small 1#i64⟩⟩ ⦃ out => out = .Err .DivisionByZero ⦄ :=
  reciprocal_zero _ zero_normal.1 zero_normal.2

end Cedar.Verified
