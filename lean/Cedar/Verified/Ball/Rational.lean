module
public import Cedar.Verified.Ball.Convert
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

open rational

structure Fits (r : Rational) (n : Nat) : Prop extends Normal r where
  smallNum : (value r.numerator).natAbs < 2^n
  smallDen : (value r.denominator).natAbs < 2^n

theorem Fits.mono {r n m} (h : Fits r n) (le : n ≤ m) : Fits r m :=
  ⟨h.toNormal,h.smallNum.trans_le (Nat.pow_le_pow_right (by decide) le),
    h.smallDen.trans_le (Nat.pow_le_pow_right (by decide) le)⟩

theorem Fits.width_le {r n} (h : Fits r n) : width r ≤ n :=
  max_le (bits_le h.num h.smallNum) (bits_le h.den h.smallDen)

theorem rat_cast (r : Rational) : (ratValue r:ℝ) = (value r.numerator:ℝ)/value r.denominator := by simp [ratValue]

theorem rat_size {r : Rational} (h : Fits r limit) : Moderate (ratValue r) := by
  have a := of_integer h.smallNum; have b := of_integer h.smallDen
  have one (z : ℤ) (nz : z ≠ 0) : (1:ℝ) ≤ |(z:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |z| by rw [← Int.natCast_natAbs]; omega)
  have db := one _ h.pos.ne'
  have eb := b.hi; rw [unit_nat] at eb
  constructor
  · intro nz
    have n : value r.numerator ≠ 0 := by intro z; simp [rat_cast,z] at nz
    rw [rat_cast,div_eq_mul_inv,abs_mul,abs_inv,unit,zpow_neg,zpow_natCast]
    apply (inv_anti₀ (by linarith : 0 < |(value r.denominator:ℝ)|) eb.le).trans
    exact le_mul_of_one_le_left (by positivity) (one _ n)
  · rw [rat_cast,div_eq_mul_inv,abs_mul,abs_inv,← div_eq_mul_inv]
    exact (div_le_self (abs_nonneg _) db).trans_lt a.hi

theorem from_rat (a : Rational) (ha : Fits a (8*limit)) (p : U64) (hp : p.val ≤ limit)
    (mode : Rounding) (run : Exec) (hr : ready (some run)) :
    rounded.Dyadic.from_rational a p mode run ⦃ success (Rounded (ratValue a) p.val mode) ⦄ := by
  simp only [rounded.Dyadic.from_rational,is_integer_eq _ ha.toNormal,bind_ok,decide_eq_true_eq,
    Rational.impl.numerator,Rational.impl.denominator,Rational.signum]
  split
  · simp
  split
  · rename_i eq
    apply spec_bind (from_integer _ ha.num le_rfl ha.smallNum); rintro d ⟨hd,fd,ed,_⟩
    rw [rat_cast,eq,Int.cast_one,div_one,← ed]
    exact dyadic_round d hd (cap_of hd.mant fd (capacity (by omega))) p mode
  rename_i ne
  have n : value a.numerator ≠ 0 := fun z => ne (ha.toNormal.zero z)
  apply spec_bind (absolute _ ha.num); rintro u ⟨hu,eu⟩
  have fit : (value u).natAbs < 2^(8*limit) := by
    rw [eu]; rcases le_total 0 (value a.numerator) with l|l
    · rw [abs_of_nonneg l]; exact ha.smallNum
    · rw [abs_of_nonpos l,Int.natAbs_neg]; exact ha.smallNum
  apply spec_bind (signum_spec _ ha.num); intro i hi
  take_ok (divide_magnitudes _ _ hu ha.den (by rw [eu]; exact abs_pos.mpr n) ha.pos fit ha.smallDen
    0#i128 0#i128 (by decide) (by decide) (decide (i < 0#i32)) p hp run hr) with z hz
  obtain ⟨s,b⟩ := z; simp
  have neg : decide (i < 0#i32) = (decide (value a.numerator < 0) != decide (value a.denominator < 0)) := by
    have e : i < 0#i32 ↔ value a.numerator < 0 := by change i.val < 0 ↔ _; rw [hi,Int.sign_neg_iff]
    simp [e,_root_.not_lt.mpr ha.pos.le]
  rw [eu,neg] at hz
  have h := divide_sign (value a.numerator) (value a.denominator)
  rw [abs_of_pos ha.pos] at h
  rw [h,sub_self,show unit 0 = 1 by simp [unit],mul_one,← rat_cast] at hz
  exact hz.round mode
end Cedar.Verified.Enclosure
