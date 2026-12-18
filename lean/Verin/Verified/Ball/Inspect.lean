module
public import Verin.Verified.Ball.Trailing
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer dyadic scaled rounding
namespace Verin.Verified.Enclosure

theorem word_quotient (xs : List U64) (i : Nat) (hi : i < xs.length) :
    mag xs / weight i % 2^64 = xs[i].val := by
  obtain ⟨t,e⟩ := digit_split xs i hi
  rw [e,Nat.add_mul_div_left _ _ (by unfold weight; positivity),Nat.div_eq_of_lt (show low xs i < weight i from low_bound _ _ hi.le),
    zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by scalar_tac)]

theorem index_cast (a : View) (n : U64) (i : Usize) (h : i = UScalar.cast .Usize n)
    (lt : n.val < a.val.length) : i.val = n.val := by
  rw [h,UScalar.cast_val_eq,Nat.mod_eq_of_lt]
  have b := a.len.hBounds
  change a.val.length < 2^UScalarTy.Usize.numBits at b; omega

theorem inspect_bit (x : Integer) (hx : valid x) (rx : room x) (p : U64)
    (inside : 2^p.val ≤ (value x).natAbs) : bits.Integer.magnitude_bit x p
    ⦃ z => z = true ↔ (value x).natAbs / 2^p.val % 2 = 1 ⦄ := by
  unfold bits.Integer.magnitude_bit
  apply spec_bind (words_spec x hx rx)
  rintro ⟨a,_⟩ ⟨_,_,e⟩; simp only at e
  have fit : p.val < 64*a.val.length := by
    by_contra! ge
    have := (mag_bound a.val).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ge); omega
  unfold magnitude.bits.bit
  step as ⟨n,hn⟩; step as ⟨m,hm⟩
  have me : m.val = a.val.length := by rw [hm,usize64]; rfl
  rw [ite_eq_right (by scalar_tac)]
  step as ⟨i,hi⟩
  have ie := index_cast a n i hi (by scalar_tac)
  have il : i.val < a.val.length := by scalar_tac
  step as ⟨w,hw⟩; step as ⟨k,hk⟩; step as ⟨v,hv⟩; step as ⟨d,hd⟩
  have test : d.val = v.val % 2 := by
    rw [hd,← Nat.and_one_is_mod]
    change (v.bv &&& (1 : BitVec 64)).toNat = _; rw [BitVec.toNat_and]; rfl
  have eq : d.val = (value x).natAbs / 2^p.val % 2 := by
    rw [test,hv,Nat.shiftRight_eq_div_pow,hw,← word_quotient a.val i.val il,← e,
      show p.val = 64*i.val + k.val by scalar_tac,pow_add,← Nat.div_div_eq_div_mul]
    change _ = mag a.val / weight i.val / 2^k.val % 2
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self (mag a.val / weight i.val),
      ← pow_succ,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by scalar_tac))]
  simp only [decide_eq_true_eq,← eq]; constructor <;> scalar_tac

theorem partial_word (xs : List U64) (i k : Nat) (hi : i < xs.length) (hk : k < 64)
    (zero : low xs i = 0) : mag xs % 2^(64*i+k) = 0 ↔ xs[i].val % 2^k = 0 := by
  obtain ⟨t,e⟩ := digit_split xs i hi
  have h : 2^64 = 2^k * 2^(64-k) := by rw [← pow_add,Nat.add_sub_of_le hk.le]
  rw [e,zero,zero_add,pow_add,h,Nat.mul_assoc (2^k)]
  unfold weight; rw [Nat.mul_mod_mul_left,Nat.add_mul_mod_self_left]
  simp

theorem inspect_tail (x : Integer) (hx : valid x) (rx : room x) (p : U64)
    (inside : 2^p.val ≤ (value x).natAbs) : bits.Integer.magnitude_has_bits_below x p
    ⦃ z => z = true ↔ (value x).natAbs % 2^p.val ≠ 0 ⦄ := by
  unfold bits.Integer.magnitude_has_bits_below
  apply spec_bind (words_spec x hx rx)
  rintro ⟨a,_⟩ ⟨_,_,e⟩; simp only at e
  have fit : p.val < 64*a.val.length := by
    by_contra! ge
    have := (mag_bound a.val).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ge); omega
  unfold magnitude.bits.any_bit_below
  step as ⟨n,hn⟩
  have nl : n.val < a.val.length := by scalar_tac
  unfold magnitude.bits.any_bit_below_loop
  apply loop.spec_decr_nat (fun i => n.val-i.val) (fun i => i.val ≤ n.val ∧ low a.val i.val = 0)
  · rintro i ⟨le,h⟩
    simp only [magnitude.bits.any_bit_below_loop.body]
    split
    · have lt : i.val < n.val := by scalar_tac
      step as ⟨m,hm⟩
      have me : m.val = a.val.length := by rw [hm,usize64]; rfl
      rw [ite_eq_left (by scalar_tac)]
      step as ⟨j,hj⟩
      have je := index_cast a i j hj (by omega)
      step as ⟨w,hw⟩
      have l : low a.val (i.val+1) = w.val * weight i.val := by
        rw [low_succ _ _ (by omega),h,zero_add]; simp [hw,je,weight]
      split
      · have nz : w.val ≠ 0 := by rename_i ne; intro z; exact (bne_iff_ne.mp ne) (UScalar.eq_of_val_eq z)
        simp only [spec_ok, true_iff,← e]
        intro z
        have d := (Nat.pow_dvd_pow 2 (show 64*(i.val+1) ≤ p.val by omega)).trans (Nat.dvd_of_mod_eq_zero z)
        have t : mag a.val % weight (i.val+1) = 0 := Nat.mod_eq_zero_of_dvd d
        obtain ⟨u,eu⟩ := tail_words a.val (i.val+1) (by omega)
        rw [eu,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show low a.val (i.val+1) < weight (i.val+1) from low_bound _ _ (by omega)),l] at t
        simp [weight,nz] at t
      · step as ⟨u,hu⟩
        exact ⟨by omega,by rw [hu,l]; simp_all,by omega⟩
    · have eq : i.val = n.val := by scalar_tac
      step as ⟨m,hm⟩
      have me : m.val = a.val.length := by rw [hm,usize64]; rfl
      rw [ite_eq_right (by scalar_tac)]
      step as ⟨k,hk⟩
      have test := partial_word a.val n.val k.val nl (by scalar_tac) (eq ▸ h)
      rw [show 64*n.val+k.val = p.val by scalar_tac,e] at test
      split
      · rename_i z; simp [test,z,Nat.mod_one]
      step as ⟨s,hs⟩
      have sk : s.val = 2^k.val := by
        rw [hs,Nat.shiftLeft_eq,one_mul,Nat.mod_eq_of_lt]
        rw [show U64.size = 2^64 by scalar_tac]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) (show k.val < 64 by scalar_tac)
      have := Nat.two_pow_pos k.val
      step as ⟨mask,hmask⟩; step as ⟨j,hj⟩
      have je := index_cast a n j hj nl
      step as ⟨w,hw⟩; step as ⟨d,hd⟩
      have de : d.val = a.val[n.val].val % 2^k.val := by
        rw [hd,← Nat.and_two_pow_sub_one_eq_mod]
        change (w.bv &&& mask.bv).toNat = _
        rw [BitVec.toNat_and]; change w.val &&& mask.val = _
        simp [hmask,sk,hw,je]
      simp [test,← de]
  · exact ⟨Nat.zero_le _,rfl⟩

end Verin.Verified.Enclosure
