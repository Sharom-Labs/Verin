module
public import Verin.Verified.Divide
@[expose] public section
open Aeneas Std Result WP verin_arithmetic magnitude
namespace Verin.Verified

def widthOk (n : Nat) := n = 32 ∨ n = 16 ∨ n = 8 ∨ n = 4 ∨ n = 2 ∨ n = 1 ∨ n = 0

theorem leading (x : U64) (p : 0 < x.val) : leading_zero_bits x
    ⦃ k => k.val < 64 ∧ 2^63 ≤ x.val * 2^k.val ∧ x.val * 2^k.val < 2^64 ⦄ := by
  unfold leading_zero_bits
  rw [ite_eq_right (by scalar_tac)]
  unfold leading_zero_bits_loop
  apply loop.spec_decr_nat (fun (_,_,w) => w.val) (fun (i,v,w) =>
    widthOk w.val ∧ v.val = x.val * 2^i.val ∧ 2^64 ≤ v.val * 2^(max 1 (2*w.val)))
  · rintro ⟨i,v,w⟩ ⟨hw,e,lb⟩
    have lt : i.val < 64 := by
      have := Nat.le_mul_of_pos_left (2^i.val) p
      by_contra! he
      have := Nat.pow_le_pow_right (by decide : 0 < 2) he
      scalar_tac
    simp only [leading_zero_bits_loop.body]
    unfold widthOk at hw
    split
    · have wp : 0 < w.val := by scalar_tac
      have half : widthOk (w.val / 2) ∧ max 1 (2*(w.val/2)) = w.val := by unfold widthOk; omega
      have pow : 2^(64-w.val)*2^w.val = 2^64 := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
      step as ⟨d,hd⟩
      · scalar_tac
      step as ⟨z,hz⟩
      rw [Nat.shiftRight_eq_div_pow] at hz
      split
      · have small : v.val < 2^(64-w.val) := by
          apply (Nat.div_eq_zero_iff.mp (show v.val / 2^(64-w.val) = 0 by rw [← hd,← hz]; scalar_tac)).resolve_left (Nat.two_pow_pos _).ne'
        have fit := Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos w.val)
        rw [pow] at fit
        step as ⟨j,hj⟩
        step as ⟨u,hu⟩
        step as ⟨t,ht⟩
        rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt (show v.val * 2^w.val < U64.size by scalar_tac)] at hu
        rw [show max 1 (2*w.val) = w.val+w.val by omega,pow_add,← Nat.mul_assoc] at lb
        rw [ht,half.2,hu,hj,pow_add,← Nat.mul_assoc,← e]; exact ⟨half.1,rfl,lb,by omega⟩
      · have large : 2^(64-w.val) ≤ v.val := by
          by_contra! he
          rw [hd,Nat.div_eq_of_lt he] at hz; scalar_tac
        have := Nat.mul_le_mul_right (2^w.val) large
        rw [pow] at this
        step as ⟨t,ht⟩
        rw [ht,half.2]; exact ⟨half.1,e,this,by omega⟩
    · have zero : w.val = 0 := by scalar_tac
      simp [zero] at lb
      simp only [spec_ok]; exact ⟨lt,by omega,by scalar_tac⟩
  · simp [widthOk]; omega

example : leading_zero_bits 1#u64 ⦃ k => k.val = 63 ⦄ := by
  apply spec_mono (leading _ (by scalar_tac))
  rintro k ⟨lt,lo,_⟩
  by_contra! h
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k.val ≤ 62 by omega)
  simp at lo; omega

end Verin.Verified
