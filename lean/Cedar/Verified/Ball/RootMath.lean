module
public import Cedar.Verified.Ball.FloorRoot
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

theorem sqrt_input {n q : ℤ} (p : Nat) (e : ℤ) (exact : Bool) (pn : 0 < n)
    (eq : q = n.natAbs.sqrt) (he : exact = true ↔ q*q = n) (large : 2^p ≤ q.natAbs) :
    Input q e (!exact) p (Real.sqrt (n * unit (2*e))) := by
  have qp : 0 ≤ q := by omega
  have q0 : (0:ℝ) ≤ q := by exact_mod_cast qp
  have n0 : (0:ℝ) < n := by exact_mod_cast pn
  have e1 : q*q ≤ n := by
    have t := Nat.sqrt_le n.natAbs
    rw [eq,← Int.natCast_mul]; exact (Int.ofNat_le.mpr t).trans (by simp [abs_of_pos pn])
  have e2 : n < (q+1)*(q+1) := by
    have t := Nat.lt_succ_sqrt n.natAbs
    rw [eq]; simpa [abs_of_pos pn] using (Int.ofNat_lt.mpr t)
  have a : (q:ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt q0 n0.le,pow_two]; exact_mod_cast e1
  have b : Real.sqrt (n:ℝ) < q+1 := by
    rw [Real.sqrt_lt (by positivity) (by linarith),pow_two]; exact_mod_cast e2
  have iff : exact = true ↔ Real.sqrt (n:ℝ) = q := by
    rw [he,Real.sqrt_eq_iff_mul_self_eq n0.le q0]; norm_cast; exact eq_comm
  refine ⟨⟨Real.sqrt n-q,?_,?_⟩⟩
  · have u := unit_pos e
    rw [two_mul,unit_add,Real.sqrt_mul n0.le,Real.sqrt_mul_self u.le]
    simp [orient,_root_.not_lt.mpr qp,abs_of_nonneg q0]
  · cases h : exact
    · have ne : Real.sqrt (n:ℝ) ≠ q := fun t => Bool.false_ne_true (h.symm.trans (iff.mpr t))
      exact .inr ⟨large,.inl ⟨rfl,sub_pos.mpr (_root_.lt_of_le_of_ne a (Ne.symm ne)),by linarith⟩⟩
    · exact .inl ⟨rfl,by rw [iff.mp h,sub_self]⟩

theorem square_size {a : ℤ} {p k l : Nat} (pa : 0 < a) (h : Span a.natAbs l) (ge : 2*p+4 ≤ l+k) :
    2^p ≤ (a*2^k).natAbs.sqrt := by
  rw [Nat.le_sqrt,Int.natAbs_mul,Int.natAbs_pow,← pow_add]
  change 2^(p+p) ≤ a.natAbs*2^k
  have lo : 2^(l+k) ≤ 2*(a.natAbs*2^k) := by
    rw [pow_add,← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (h.lower (by omega))
  have le := (Nat.pow_le_pow_right (by decide : 0 < 2) (show p+p+1 ≤ l+k by omega)).trans lo
  rw [pow_succ] at le; omega

theorem even_exponent (a : D) (ha : Bounded a) (e r : I128) (he : e.val = a.exponent.val)
    (hr : r.val = e.val.tmod 2) :
    (if r != 0#i128 then do
      let m ← bits.Integer.shift_left a.mantissa 1#u64
      let f ← e - 1#i128
      ok (m,f)
    else ok (a.mantissa,e)) ⦃ t => valid t.1 ∧ (value t.1).natAbs < 2^(limit+1) ∧
      real a = value t.1*unit t.2.val ∧ t.2.val%2 = 0 ∧ |t.2.val| ≤ 2^80 ⦄ := by
  have lim := ha.size; have := space
  have heven : r.val = 0 ↔ e.val%2 = 0 := by
    rw [hr,← Int.dvd_iff_tmod_eq_zero,← Int.dvd_iff_emod_eq_zero]
  split
  · apply spec_bind (left _ ha.mant _ (by scalar_tac)); rintro m ⟨hm,em⟩
    step as ⟨f,hf⟩
    refine ⟨hm,?_,?_,by scalar_tac,by rw [abs_le]; scalar_tac⟩
    · simp only [em,Int.natAbs_mul,Int.natAbs_pow,pow_succ]
      exact Nat.mul_lt_mul_of_pos_right ha.fit (by decide)
    · rw [real,show a.exponent.val = f.val+1 by scalar_tac,unit_add]; simp [em,unit]; ring
  · simp only [spec_ok]; exact ⟨ha.mant,ha.fit.mono (by omega),by rw [he]; rfl,by scalar_tac,by rw [abs_le]; scalar_tac⟩
end Cedar.Verified.Enclosure
