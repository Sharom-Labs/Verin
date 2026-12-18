module
public import Verin.Verified.CorrectDigit
@[expose] public section
open Aeneas Std Result WP verin_arithmetic
namespace Verin.Verified

theorem weight_pos (n : Nat) : 0 < weight n := Nat.two_pow_pos _

theorem digitAt_lt (xs : List U64) (i : Nat) : digitAt xs i < 2^64 := by unfold digitAt; scalar_tac

theorem low_digit (xs : List U64) (i : Nat) (h : i < xs.length) :
    low xs (i+1) = low xs i + digitAt xs i * weight i := by
  rw [low_succ _ _ h]; simp [digitAt,h,weight]

theorem normalize_top (xs ys : List U64) (s : Nat) (slt : s < 64) (pos : 0 < xs.length)
    (eq : mag ys = mag xs * 2^s)
    (size : ys.length = xs.length ∨ ys.length = xs.length+1 ∧ weight xs.length ≤ mag ys)
    (lo : 2^63 ≤ digitAt xs (xs.length-1) * 2^s)
    (hi : digitAt xs (xs.length-1) * 2^s < 2^64) :
    ys.length = xs.length ∧ 2^63 ≤ digitAt ys (xs.length-1) := by
  let i := xs.length-1
  have len : xs.length = i+1 := by unfold i; omega
  have e : mag xs = low xs i + digitAt xs i * weight i := by
    unfold mag; rw [len,low_digit _ _ (by omega)]
  have bound : low xs i < weight i := low_bound _ _ (by omega)
  have small : mag xs < (digitAt xs i+1)*weight i := by rw [e,Nat.succ_mul]; omega
  have fit : mag ys < weight xs.length := by
    have le := Nat.mul_le_mul_right (weight i) (show (digitAt xs i+1)*2^s ≤ 2^64 by
      have pow : 2^64 = 2^(64-s)*2^s := by rw [← pow_add,Nat.sub_add_cancel slt.le]
      change digitAt xs i * 2^s < _ at hi
      rw [pow,Nat.mul_lt_mul_right (Nat.two_pow_pos _)] at hi
      rw [pow]; exact Nat.mul_le_mul_right _ hi)
    rw [eq,len,weight_add,Nat.mul_comm (weight i)]
    rw [Nat.mul_right_comm (digitAt xs i+1)] at le
    exact (Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos s)).trans_le le
  have ly : ys.length = xs.length := by omega
  refine ⟨ly,?_⟩
  have ey : mag ys = low ys i + digitAt ys i * weight i := by
    unfold mag; rw [ly,len,low_digit _ _ (by omega)]
  have by' : low ys i < weight i := low_bound _ _ (by omega)
  have lower := Nat.mul_le_mul_right (weight i) lo
  rw [Nat.mul_right_comm] at lower
  rw [ey,e,Nat.add_mul] at eq
  change 2^63 * weight i ≤ digitAt xs i * weight i * 2^s at lower
  change 2^63 ≤ digitAt ys i
  by_contra! bad
  have := Nat.mul_le_mul_right (weight i) bad
  rw [Nat.succ_mul] at this; omega


theorem make_preview (d r : Words) (l s : Nat) (v w : U128) (len : d.val.length = l)
    (two : 2 ≤ l) (fit : s+l < r.val.length) (top : v.val = digitAt d.val (l-1))
    (next : w.val = digitAt d.val (l-2)) (high : 2^63 ≤ v.val)
    (small : mag r.val < 2^64*(mag d.val*weight s)) :
    Preview (mag r.val) (mag d.val*weight s) (weight (s+l-2))
      (digitAt r.val (s+l)*2^64+digitAt r.val (s+l-1)) (digitAt r.val (s+l-2)) v.val w.val := by
  let i := l-2
  let j := s+l-2
  have li : l = i+1+1 := by unfold i; omega
  have lj : s+l = j+1+1 := by unfold j; omega
  have eq : weight j = weight i * weight s := by rw [← weight_add,show i+s=j by omega]
  have clr : clearFrom r.val (s+l+1) := by
    apply clear_bound
    have le := Nat.mul_lt_mul_of_pos_right (mag_bound d.val) (weight_pos s)
    rw [len,← weight_add,Nat.add_comm] at le
    rw [weight_add,Nat.mul_comm]; exact small.trans (Nat.mul_lt_mul_of_pos_left le (by decide))
  have re : mag r.val = ((digitAt r.val (s+l)*2^64+digitAt r.val (s+l-1))*2^64+
      digitAt r.val j)*weight j + low r.val j := by
    rw [low_clear clr,low_digit _ _ fit,show low r.val (s+l) = low r.val (j+1+1) by rw [← lj],
        low_digit _ (j+1) (by omega),low_digit _ j (by omega),lj,weight_add,weight_add,
        Nat.add_sub_cancel]
    rw [weight_add,show weight 1 = 2^64 by rfl]
    ring
  have de : mag d.val*weight s = (v.val*2^64+w.val)*weight j + low d.val i * weight s := by
    unfold mag; rw [len,li,low_digit _ _ (by omega),low_digit _ _ (by omega),top,next,
      show l-1=i+1 by omega,show l-2=i by omega,weight_add,eq]
    change (low d.val i + _ + _ * (weight i * 2^64)) * _ = _; ring
  have rb : low r.val j < weight j := low_bound _ _ (by omega)
  have db : low d.val i * weight s < weight j := by
    rw [eq]; exact Nat.mul_lt_mul_of_pos_right (low_bound _ _ (by omega)) (weight_pos _)
  refine ⟨weight_pos _,high,by rw [top]; exact digitAt_lt _ _,by rw [next]; exact digitAt_lt _ _,
    digitAt_lt _ _,?_,?_,?_,?_,small⟩
  · rw [re]; exact Nat.le_add_right _ _
  · rw [re,Nat.succ_mul]; exact Nat.add_lt_add_left rb _
  · rw [de]; exact Nat.le_add_right _ _
  · rw [de,Nat.succ_mul]; exact Nat.add_lt_add_left db _

end Verin.Verified
