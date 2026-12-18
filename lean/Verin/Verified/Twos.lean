module
public import Verin.Verified.Multiply
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer
namespace Verin.Verified

def twos (n k : Nat) : Prop := ∃ u, n = u * 2^k ∧ u%2 = 1

theorem twos_lt {n k m : Nat} (h : twos n k) (bound : n < 2^m) : k < m := by
  obtain ⟨u,rfl,odd⟩ := h
  by_contra! he
  have := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have := Nat.le_mul_of_pos_left (2^k) (show 0 < u by omega)
  omega

theorem trailing64 (x : U64) (pos : 0 < x.val) :
    magnitude.trailing_zero_bits x ⦃ k => twos x.val k.val ∧ k.val < 64 ⦄ := by
  unfold magnitude.trailing_zero_bits
  rw [ite_eq_right (by scalar_tac)]
  unfold magnitude.trailing_zero_bits_loop
  apply loop.spec_decr_nat (fun (_,v) => v.val) (fun (i,v) =>
    0 < v.val ∧ x.val = v.val * 2^i.val)
  · rintro ⟨i,v⟩ ⟨pv,e⟩
    have lt : i.val < 64 := by
      have := Nat.le_mul_of_pos_left (2^i.val) pv
      by_contra! he
      have := Nat.pow_le_pow_right (by decide : 0 < 2) he
      scalar_tac
    simp only [magnitude.trailing_zero_bits_loop.body]
    step as ⟨d,hd⟩
    have test : d.val = v.val % 2 := by
      rw [hd,← Nat.and_one_is_mod]
      change (v.bv &&& (1 : BitVec 64)).toNat = _; rw [BitVec.toNat_and]; rfl
    split
    · have even : v.val%2 = 0 := by scalar_tac
      step as ⟨w,hw⟩
      step as ⟨j,hj⟩
      rw [Nat.shiftRight_eq_div_pow] at hw
      refine ⟨by omega,?_,by omega⟩
      rw [hj,pow_succ,← Nat.mul_assoc,Nat.mul_right_comm,show w.val * 2 = v.val by omega,e.symm]
    · simp only [spec_ok]; exact ⟨⟨v.val,e,by scalar_tac⟩,lt⟩
  · simp [pos]

theorem trailing128 (x : U128) (pos : 0 < x.val) :
    gcd.trailing_zero_bits x ⦃ k => twos x.val k.val ∧ k.val < 128 ⦄ := by
  unfold gcd.trailing_zero_bits
  step as ⟨lo,hl⟩
  have l : lo.val = x.val % 2^64 := by scalar_tac
  split
  · apply spec_mono (trailing64 lo (by scalar_tac))
    rintro k ⟨⟨u,hu,odd⟩,lt⟩
    refine ⟨⟨u + x.val / 2^64 * 2^(64-k.val),?_,?_⟩,by omega⟩
    · rw [Nat.add_mul,← hu,Nat.mul_assoc,← pow_add,Nat.sub_add_cancel lt.le]; omega
    · rw [show 64-k.val = (63-k.val)+1 by omega,pow_succ 2 (63-k.val),← Nat.mul_assoc]; omega
  · have zero : lo.val = 0 := by scalar_tac
    step as ⟨a,ha⟩
    step as ⟨hi,hh⟩
    rw [Nat.shiftRight_eq_div_pow] at ha
    have h : hi.val = x.val / 2^64 := by scalar_tac
    apply spec_bind (trailing64 hi (by omega))
    rintro k ⟨⟨u,hu,odd⟩,lt⟩
    step as ⟨j,hj⟩
    refine ⟨⟨u,?_,odd⟩,by scalar_tac⟩
    rw [hj,Nat.add_comm,pow_add,← Nat.mul_assoc,← hu]; scalar_tac

theorem twos_dvd {x i : Nat} (h : twos x i) (j : Nat) : 2^j ∣ x ↔ j ≤ i := by
  obtain ⟨u,rfl,odd⟩ := h
  constructor
  · intro dv
    by_contra! lt
    have d := dvd_trans (Nat.pow_dvd_pow 2 lt) dv
    rw [pow_succ,Nat.mul_comm] at d
    have : 2 ∣ u := Nat.dvd_of_mul_dvd_mul_right (Nat.two_pow_pos i) d
    omega
  · intro le; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 le) _

theorem common {x y i j k : Nat} (hx : twos x i) (hy : twos y j) (h : twos (x ||| y) k) :
    k = min i j := by
  have eq (n : Nat) : n ≤ k ↔ n ≤ min i j := by
    rw [← twos_dvd h, _root_.le_min_iff,← twos_dvd hx,← twos_dvd hy]
    simp only [Nat.dvd_iff_mod_eq_zero,Nat.or_mod_two_pow,Nat.or_eq_zero_iff]
  exact Nat.le_antisymm ((eq k).mp le_rfl) ((eq _).mpr le_rfl)

end Verin.Verified
