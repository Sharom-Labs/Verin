module
public import Verin.Verified.Window
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer
namespace Verin.Verified

/-- With a one-word answer, all bits above the two source words vanish,
    and the high source word fits in the fragment retained by the shift. -/
theorem shifted_value (xs : List U64) (i s x z : Nat) (lt : s < 64) (hi : i < xs.length)
    (small : mag xs < 2^64 * (2^s * weight i))
    (hx : x = digitAt xs i / 2^s)
    (hz : z * 2^s = x * 2^s + digitAt xs (i+1) % 2^s * 2^64) :
    z = mag xs / (2^s * weight i) := by
  have up : mag xs < weight (i+1+1) := by
    rw [weight_add,weight_add,show weight 1 = 2^64 by rfl]
    apply small.trans_le
    rw [Nat.mul_comm (2^64),Nat.mul_comm (2^s)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) lt.le))
  have decomp : mag xs = low xs i + digitAt xs i * weight i + digitAt xs (i+1) * (weight i * 2^64) := by
    rw [low_clear (clear_bound up),low,low,← show weight 1 = 2^64 by rfl,← weight_add]; rfl
  have high : digitAt xs (i+1) < 2^s := by
    by_contra! he
    have t := Nat.mul_le_mul_right (weight i*2^64) he
    rw [← Nat.mul_assoc,Nat.mul_comm _ (2^64)] at t; omega
  rw [Nat.mod_eq_of_lt high] at hz
  let r := low xs i + digitAt xs i % 2^s * weight i
  have bound : r < 2^s * weight i := by
    have t := Nat.mul_le_mul_right (weight i) (Nat.mod_lt (digitAt xs i) (Nat.two_pow_pos s))
    rw [Nat.succ_mul] at t
    have l : low xs i < weight i := low_bound _ _ hi.le
    unfold r; omega
  have eq : mag xs = 2^s * weight i * z + r := by
    have ex : x * 2^s + digitAt xs i % 2^s = digitAt xs i := by rw [hx,Nat.div_add_mod']
    rw [decomp,show 2^s * weight i * z = z * 2^s * weight i by ring,hz,← ex]
    unfold r; ring
  rw [eq,Nat.mul_add_div (by omega),Nat.div_eq_of_lt bound,Nat.add_zero]

theorem shifted_word_spec (a : View) (s : U64) (small : mag a.val / 2^s.val < 2^64) :
    magnitude.shifted_word a s ⦃ w => w.val = mag a.val / 2^s.val ⦄ := by
  unfold magnitude.shifted_word
  step as ⟨n,hn⟩; step as ⟨m,hm⟩
  have me : m.val = a.val.length := by rw [hm,usize64]; rfl
  split
  · have le : 64*a.val.length ≤ s.val := by scalar_tac
    have h := (mag_bound a.val).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) le)
    simp [Nat.div_eq_of_lt h]
  · step as ⟨i,hi⟩
    have iz : i.val = n.val := by
      rw [hi,UScalar.cast_val_eq,Nat.mod_eq_of_lt]
      have h := a.len.hBounds
      change a.val.length < 2^UScalarTy.Usize.numBits at h; scalar_tac
    step as ⟨j,hj⟩; step as ⟨k,hk⟩
    have ke : k.val = s.val%64 := by scalar_tac
    have lt : i.val < a.val.length := by scalar_tac
    step as ⟨u,hu⟩; step as ⟨x,hx⟩
    rw [Nat.shiftRight_eq_div_pow] at hx
    have ex : x.val = digitAt a.val i.val / 2^k.val := by simp [hx,hu,digitAt,lt]
    apply spec_mono (right_digit a k (by omega) i lt x ex)
    intro z hz
    have p : 2^s.val = 2^k.val * weight i.val := by unfold weight; rw [← pow_add]; congr 1; omega
    rw [p] at small ⊢
    exact shifted_value _ _ _ _ _ (by omega) lt ((Nat.div_lt_iff_lt_mul (by unfold weight; positivity)).mp small) ex hz

theorem short_truncation (x : Integer) (hx : valid x) (roomX : room x) (s : U64)
    (small : (value x).natAbs / 2^s.val < 2^63) : bits.Integer.shift_right_small x s
      ⦃ z => valid z ∧ value z = signed (decide (value x < 0)) ((value x).natAbs / 2^s.val) ⦄ := by
  unfold bits.Integer.shift_right_small
  apply spec_bind (words_spec x hx roomX)
  rintro ⟨a,_⟩ ⟨_,_,e⟩; simp only at e
  apply spec_bind (shifted_word_spec a s (by rw [e]; omega))
  intro v hv; rw [e] at hv
  apply spec_bind (UScalar.hcast_inBounds_spec .I64 v (by scalar_tac)); intro i hi
  apply spec_bind (negative x hx); intro b hb
  cases b
  · simp only [Bool.false_eq_true,ite_false,Integer.small,spec_ok]
    refine ⟨trivial,?_⟩
    change i.val = _
    have pos : 0 ≤ value x := by simp [signed] at hb; omega
    simp [signed,hi,hv,_root_.not_lt.mpr pos]
  · simp only [ite_true]
    step as ⟨j,hj⟩
    simp only [Integer.small,spec_ok]
    refine ⟨trivial,?_⟩
    change j.val = _
    simp only [signed,ite_true] at hb
    by_cases neg : value x < 0
    · simp [signed,neg,hj,hi,hv]
    · have zero : value x = 0 := by omega
      simp [signed,hj,hi,hv,zero]

end Verin.Verified
