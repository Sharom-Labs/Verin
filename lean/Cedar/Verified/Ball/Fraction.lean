module
public import Cedar.Verified.Ball.Product
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

theorem floor_bounds {a b q r : ℤ} (ap : 0 < a) (bp : 0 < b) (law : floorLaw a b q r) :
    0 ≤ q ∧ q ≤ a ∧ 0 ≤ r ∧ r < b := by
  obtain ⟨e,hr⟩ := law
  have h : 0 ≤ r ∧ r < b := by omega
  have l : 0 ≤ q := by by_contra! lt; have := mul_neg_of_neg_of_pos lt bp; nlinarith
  exact ⟨l,by have := mul_le_mul_of_nonneg_left (show 1 ≤ b by omega) l; linarith,h⟩

theorem floor_large {a b q r : ℤ} {p i j k : Nat} (ap : 0 < a) (bp : 0 < b)
    (sa : Span a.natAbs i) (sb : Span b.natAbs j) (fit : j+p+2 ≤ i+k)
    (law : floorLaw (a*2^k) b q r) : (2:ℤ)^p ≤ q := by
  have bound : 2^(j+p+2) ≤ 2*(a.natAbs*2^k) := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) fit).trans
    rw [pow_add,← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (sa.lower (by omega))
  have lo : (2:ℤ)^(j+p+2) ≤ 2*(a*2^k) := by
    have t := (show (2:ℤ)^(j+p+2) ≤ 2*((a.natAbs:ℤ)*2^k) by exact_mod_cast bound)
    simpa [abs_of_pos ap] using t
  have hi : b < (2:ℤ)^j := by
    have t : (b.natAbs:ℤ) < 2^j := by exact_mod_cast sb.1
    simpa [abs_of_pos bp] using t
  have big := mul_lt_mul_of_pos_right hi (by positivity : (0:ℤ) < 2^p)
  rw [pow_add,pow_add] at lo
  obtain ⟨e,hr⟩ := law
  by_contra! hq
  have := mul_le_mul_of_nonneg_right (show q+1 ≤ 2^p by omega) bp.le
  nlinarith [show r < b by omega]

theorem fraction_input {a b q r : ℤ} {p k : Nat} (f g : ℤ) (neg : Bool)
    (bp : 0 < b) (law : floorLaw (a*2^k) b q r) (lo : (2:ℤ)^p ≤ q) :
    Input (if neg then -q else q) (f-g-k) (!decide (r = 0)) p
      (orient neg ((a:ℝ)/b) * unit (f-g)) := by
  have qp : 0 < q := _root_.lt_of_lt_of_le (by positivity) lo
  have s : decide ((if neg then -q else q) < 0) = neg := by cases neg <;> simp [qp,_root_.not_lt.mpr qp.le]
  have t : (if neg then -q else q).natAbs = q.natAbs := by split <;> simp
  have hi : 2^p ≤ q.natAbs := by exact_mod_cast (show (2:ℤ)^p ≤ q.natAbs by simpa [abs_of_pos qp])
  obtain ⟨eq,hr⟩ := law
  have e : (q:ℝ)*b+r = a*2^k := by exact_mod_cast eq
  have pos : (0:ℝ) < b := by exact_mod_cast bp
  refine ⟨⟨(r:ℝ)/b,?_,?_⟩⟩
  · rw [s,t,show unit (f-g) = unit (f-g-k)*2^k by rw [← unit_nat,← unit_add,sub_add_cancel]]
    have qv : (q.natAbs:ℝ) = q := by simp [abs_of_pos (show (0:ℝ)<q by exact_mod_cast qp)]
    rw [qv]; cases neg <;> simp only [orient,ite_true,ite_false,Bool.false_eq_true] <;> field_simp <;> rw [mul_comm (b:ℝ) (q:ℝ),e] <;> ring
  · by_cases z : r = 0
    · exact .inl (by simp [z])
    · exact .inr ⟨by rw [t]; exact hi,.inl ⟨by simp [z],div_pos (by exact_mod_cast (show 0 < r by omega)) pos,
        (div_lt_one pos).mpr (by exact_mod_cast (show r < b by omega))⟩⟩
end Cedar.Verified.Enclosure
