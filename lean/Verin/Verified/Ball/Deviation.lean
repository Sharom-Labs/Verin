module
public import Verin.Verified.Ball.ToRat
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer dyadic scaled rounding
namespace Verin.Verified.Enclosure

open rational

theorem product_size {a b : ℤ} {n m : Nat} (ha : a.natAbs < 2^n) (hb : b.natAbs < 2^m) :
    (a*b).natAbs < 2^(n+m) := by rw [Int.natAbs_mul,pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt ha hb

theorem reduced_bound {a b c d : ℤ} {n : Nat} (cop : IsCoprime a b) (p : 0 < b) (q : 0 < d)
    (e : a*d = c*b) (hc : c.natAbs < 2^n) (hd : d.natAbs < 2^n) :
    a.natAbs < 2^n ∧ b.natAbs < 2^n := by
  have dvd : b ∣ d := cop.symm.dvd_of_dvd_mul_left (by rw [e]; exact dvd_mul_left _ _)
  have le := Int.le_of_dvd q dvd
  have ad := congrArg Int.natAbs e; rw [Int.natAbs_mul,Int.natAbs_mul] at ad
  have h := Nat.mul_le_mul_left a.natAbs (show b.natAbs ≤ d.natAbs by omega)
  have al := Nat.le_of_mul_le_mul_right (h.trans ad.le) (show 0 < b.natAbs by omega)
  omega

theorem deviation {a b r : Rational} {n m : Nat} (ha : Fits a n) (hb : Fits b m) (hr : Normal r)
    (e : ratValue r = ratValue a-ratValue b) : Fits r (n+m+1) := by
  let c := value a.numerator*value b.denominator - value b.numerator*value a.denominator
  let d := value a.denominator*value b.denominator
  have id : value r.numerator*d = c*value r.denominator := by
    apply Int.cast_injective (α := ℚ)
    have := ha.toNormal.nonzero; have := hb.toNormal.nonzero; have := hr.nonzero
    unfold ratValue at e; unfold c d; push_cast; field_simp at e; linarith
  have hd := product_size ha.smallDen hb.smallDen
  have left := product_size ha.smallNum hb.smallDen
  have right := product_size hb.smallNum ha.smallDen
  rw [Nat.add_comm m n] at right
  have hc : c.natAbs < 2^(n+m+1) := by unfold c; rw [pow_succ]; omega
  have h := reduced_bound hr.cop hr.pos (mul_pos ha.pos hb.pos) id hc (by rw [pow_succ]; omega)
  exact ⟨hr,h.1,h.2⟩

theorem rat_abs (r : Rational) {n : Nat} (h : Fits r n) : Rational.abs r
    ⦃ t => Fits t n ∧ (ratValue t:ℝ) = |(ratValue r:ℝ)| ⦄ := by
  unfold Rational.abs; apply spec_bind (absolute _ h.num); rintro u ⟨hu,eu⟩
  rw [integer_clone,bind_ok]; simp only [spec_ok]
  have e : (value u).natAbs = (value r.numerator).natAbs := by
    rw [eu]; rcases le_total 0 (value r.numerator) with l|l
    · rw [abs_of_nonneg l]
    · rw [abs_of_nonpos l,Int.natAbs_neg]
  refine ⟨⟨⟨hu,h.den,h.pos,?_⟩,by change (value u).natAbs < _; rw [e]; exact h.smallNum,h.smallDen⟩,?_⟩
  · have c := h.cop; rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_eq_natAbs] at c ⊢; simpa only [e] using c
  · rw [rat_cast,rat_cast,div_eq_mul_inv,div_eq_mul_inv,abs_mul,abs_inv,
      abs_of_pos (show (0:ℝ)<value r.denominator by exact_mod_cast h.pos)]
    simp [eu]
end Verin.Verified.Enclosure
