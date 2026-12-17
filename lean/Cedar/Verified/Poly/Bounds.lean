module
public import Cedar.Verified.Poly.Embed
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer rational
namespace Cedar.Verified.Poly

def ZB (n : Nat) (x : Z) := valid x ∧ limbs x ≤ n
def QB (n : Nat) (x : Q) := Normal x ∧ width x ≤ n

theorem zFits {n : Nat} {xs : List Z} (h : Fits (ZB n) xs) : Fits valid xs := fun i hi => (h i hi).1
theorem qFits {n : Nat} {xs : List Q} (h : Fits (QB n) xs) : Fits Normal xs := fun i hi => (h i hi).1

theorem zGrow {n m : Nat} {x : Z} (h : ZB n x) (le : n ≤ m) : ZB m x := ⟨h.1,h.2.trans le⟩
theorem qGrow {n m : Nat} {x : Q} (h : QB n x) (le : n ≤ m) : QB m x := ⟨h.1,h.2.trans le⟩

theorem zNil (n : Nat) : ZB n z0 := ⟨trivial,by simp [limbs]⟩
theorem qNil {n : Nat} (h : 1 ≤ n) : QB n q0 := ⟨zero_normal.1,by simpa [q0,z0,z1,width,limbs]⟩

theorem frac_size {x : Q} (hx : Normal x) {a b : ℤ} (pos : 0 < b) (eq : ratValue x = (a : ℚ)/b) :
    (value x.numerator).natAbs ≤ a.natAbs ∧ (value x.denominator).natAbs ≤ b.natAbs := by
  have cross : value x.numerator * b = a * value x.denominator := by
    have e := (div_eq_div_iff hx.nonzero (show (b : ℚ) ≠ 0 by exact_mod_cast pos.ne')).mp eq
    exact_mod_cast e
  have dv : value x.denominator ∣ b := hx.cop.symm.dvd_of_dvd_mul_left (by rw [cross]; exact dvd_mul_left _ _)
  obtain ⟨k,hk⟩ := dv
  have kp := cofactor_pos pos hx.pos (show k*value x.denominator = b by rw [mul_comm,← hk])
  have ea : value x.numerator*k = a := by
    apply mul_right_cancel₀ hx.pos.ne'; rw [← cross,hk]; ring
  rw [← ea,hk,Int.natAbs_mul,Int.natAbs_mul]
  exact ⟨Nat.le_mul_of_pos_right _ (by omega),Nat.le_mul_of_pos_right _ (by omega)⟩

theorem qTimes {n m : Nat} {x y : Q} (hx : QB n x) (hy : QB m y) (run : Exec) (hr : ready (some run))
    (cap : workspace (n+m)) : Rational.multiply x y run
    ⦃ out => ∃ z, out = .Ok z ∧ QB (n+m) z ∧ ratValue z = ratValue x * ratValue y ⦄ := by
  apply spec_mono (rational_multiply_spec x y hx.1 hy.1 (cap.down (Nat.add_le_add hx.2 hy.2)) run hr)
  rintro _ ⟨z,rfl,hz,e⟩
  have le := frac_size hz (Int.mul_pos hx.1.pos hy.1.pos) (a := value x.numerator*value y.numerator)
    (by rw [e]; simp [ratValue,div_mul_div_comm])
  have a := hx.2; have b := hy.2; unfold width at a b
  rw [Int.natAbs_mul,Int.natAbs_mul] at le
  refine ⟨z,rfl,⟨hz,max_le (limbs_le hz.num ?_) (limbs_le hz.den ?_)⟩,e⟩
  · rw [weight_add]; exact le.1.trans_lt (Nat.mul_lt_mul_of_lt_of_lt
      ((limbs_bound _).trans_le (weight_mono (by omega))) ((limbs_bound _).trans_le (weight_mono (by omega))))
  · rw [weight_add]; exact le.2.trans_lt (Nat.mul_lt_mul_of_lt_of_lt
      ((limbs_bound _).trans_le (weight_mono (by omega))) ((limbs_bound _).trans_le (weight_mono (by omega))))

theorem qSumSize {n m : Nat} {x y z : Q} (hx : QB n x) (hy : QB m y) (hz : Normal z)
    (e : ratValue z = ratValue x + ratValue y) : QB (n+m+1) z := by
  have le := frac_size hz (Int.mul_pos hx.1.pos hy.1.pos)
    (a := value x.numerator*value y.denominator+value y.numerator*value x.denominator)
    (by rw [e]; unfold ratValue; push_cast; have := hx.1.nonzero; have := hy.1.nonzero; field_simp)
  have a := hx.2; have b := hy.2; unfold width at a b
  have product (i j : Z) (hi : limbs i ≤ n) (hj : limbs j ≤ m) : (value i * value j).natAbs < weight (n+m) := by
    rw [Int.natAbs_mul,weight_add]; exact Nat.mul_lt_mul_of_lt_of_lt
      ((limbs_bound _).trans_le (weight_mono hi)) ((limbs_bound _).trans_le (weight_mono hj))
  have := product x.numerator y.denominator (by omega) (by omega)
  have := product x.denominator y.numerator (by omega) (by omega)
  have := product x.denominator y.denominator (by omega) (by omega)
  rw [mul_comm (value y.numerator)] at le
  refine ⟨hz,max_le (limbs_le hz.num ?_) (limbs_le hz.den ?_)⟩ <;>
    rw [weight_add,show weight 1 = 2^64 by rfl] <;> omega

theorem qPlus {n m : Nat} {x y : Q} (hx : QB n x) (hy : QB m y) (run : Exec) (hr : ready (some run))
    (cap : workspace (n+m+1)) : Rational.add x y run
    ⦃ out => ∃ z, out = .Ok z ∧ QB (n+m+1) z ∧ ratValue z = ratValue x + ratValue y ⦄ := by
  apply spec_mono (rational_add_spec x y hx.1 hy.1 (cap.down (Nat.succ_le_succ (Nat.add_le_add hx.2 hy.2))) run hr)
  rintro _ ⟨z,rfl,hz,e⟩; exact ⟨z,rfl,qSumSize hx hy hz e,e⟩

theorem qMinus {n m : Nat} {x y : Q} (hx : QB n x) (hy : QB m y) (run : Exec) (hr : ready (some run))
    (cap : workspace (n+m+1)) : Rational.subtract x y run
    ⦃ out => ∃ z, out = .Ok z ∧ QB (n+m+1) z ∧ ratValue z = ratValue x - ratValue y ⦄ := by
  unfold Rational.subtract
  apply spec_bind (rational_negate_spec y hy.1)
  rintro t ⟨⟨ht,et⟩,lt⟩
  simpa only [et,sub_eq_add_neg] using qPlus hx (show QB m t from ⟨ht,lt.trans hy.2⟩) run hr cap

theorem zTimes {n m : Nat} {x y : Z} (hx : ZB n x) (hy : ZB m y) (run : Exec) (hr : ready (some run))
    (cap : workspace (n+m)) : arithmetic.Integer.multiply x y run
    ⦃ out => ∃ z, out = .Ok z ∧ ZB (n+m) z ∧ value z = value x * value y ⦄ := by
  have h := cap.1
  have le := Nat.add_le_add hx.2 hy.2
  apply spec_mono (multiply_spec x y hx.1 hy.1 run hr (by omega))
  rintro _ ⟨z,rfl,hz,e⟩; exact ⟨z,rfl,⟨hz,(product_limbs hz e).trans le⟩,e⟩

theorem zPlus {n m : Nat} {x y : Z} (hx : ZB n x) (hy : ZB m y) (cap : workspace (n+m+1)) :
    arithmetic.Integer.add x y ⦃ z => ZB (n+m+1) z ∧ value z = value x + value y ⦄ := by
  have h := cap.1; have := hx.2; have := hy.2
  apply spec_mono (integer_add_spec x y hx.1 hy.1 (has_room (by omega)) (has_room (by omega)))
  rintro z ⟨hz,e⟩; exact ⟨⟨hz,(sum_limbs hz e).trans (by omega)⟩,e⟩

theorem zMinus {n m : Nat} {x y : Z} (hx : ZB n x) (hy : ZB m y) (cap : workspace (n+m+1)) :
    arithmetic.Integer.subtract x y ⦃ z => ZB (n+m+1) z ∧ value z = value x - value y ⦄ := by
  have h := cap.1; have := hx.2; have := hy.2
  apply spec_mono (integer_subtract_spec x y hx.1 hy.1 (has_room (by omega)) (has_room (by omega)))
  rintro z ⟨hz,e⟩
  have := (limbs_bound x).trans_le (weight_mono (show limbs x ≤ n+m by omega))
  have := (limbs_bound y).trans_le (weight_mono (show limbs y ≤ n+m by omega))
  exact ⟨⟨hz,limbs_le hz (by rw [weight_add,show weight 1 = 2^64 by rfl]; omega)⟩,e⟩

end Cedar.Verified.Poly
