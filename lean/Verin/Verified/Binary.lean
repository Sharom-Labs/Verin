module
public import Verin.Verified.Twos
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer
namespace Verin.Verified

theorem strip_right (x y k : Nat) (odd : x%2 = 1) :
    Nat.gcd x (y*2^k) = Nat.gcd x y := by
  have h : Nat.Coprime 2 x := Nat.coprime_two_left.mpr ⟨x/2,by omega⟩
  rw [Nat.gcd_comm,(h.pow_left k).gcd_mul_right_cancel,Nat.gcd_comm]

theorem restore (x y i j : Nat) (ox : x%2=1) (oy : y%2=1) :
    Nat.gcd x (y*2^j) * 2^min i j = Nat.gcd (x*2^i) (y*2^j) := by
  rw [strip_right _ _ _ ox]
  by_cases h : i ≤ j
  · rw [Nat.min_eq_left h,show y*2^j = y*2^(j-i)*2^i by
          rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel h],Nat.gcd_mul_right,strip_right _ _ _ ox]
  · rw [Nat.min_eq_right (by omega),show x*2^i = x*2^(i-j)*2^j by
          rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)],Nat.gcd_mul_right,
          Nat.gcd_comm _ y, Nat.gcd_comm _ y,strip_right _ _ _ oy]

theorem binary_loop (a b : U128) (odd : a.val%2=1) (pos : 0 < b.val) :
    gcd.binary_gcd_loop a b ⦃ z => z.val = Nat.gcd a.val b.val ⦄ := by
  unfold gcd.binary_gcd_loop
  apply loop.spec_decr_nat (fun (x,y) => x.val+y.val) (fun (x,y) =>
    x.val%2=1 ∧ 0 < y.val ∧ Nat.gcd x.val y.val = Nat.gcd a.val b.val)
  · rintro ⟨x,y⟩ ⟨ox,py,e⟩
    simp only [gcd.binary_gcd_loop.body]
    apply spec_bind (trailing128 y py)
    rintro k ⟨⟨u,eu,ou⟩,lt⟩
    step as ⟨z,hz⟩
    rw [Nat.shiftRight_eq_div_pow] at hz
    have ze : z.val = u := by rw [hz,eu,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    have le : z.val ≤ y.val := by rw [hz]; exact Nat.div_le_self _ _
    rw [eu,strip_right _ _ _ ox,← ze] at e
    clear hz
    split
    · have h : z.val < x.val := by scalar_tac
      step as ⟨d,hd⟩
      have nz : d ≠ 0#u128 := by scalar_tac
      simp [nz,hd,Nat.gcd_sub_self_right h.le,Nat.gcd_comm z.val x.val,e]
      omega
    · have h : x.val ≤ z.val := by scalar_tac
      step as ⟨d,hd⟩
      split
      · have eq : z.val = x.val := by scalar_tac
        simpa [eq] using e
      · have nz : d.val ≠ 0 := by scalar_tac
        simp only [spec_ok]; rw [hd,Nat.gcd_sub_self_right h,e]; omega
  · exact ⟨odd,pos,rfl⟩



theorem binary_spec (x y : U128) : gcd.binary_gcd x y ⦃ z => z.val = Nat.gcd x.val y.val ⦄ := by
  unfold gcd.binary_gcd
  split
  · rename_i h; simp [h]
  split
  · rename_i h; simp [h]
  have px : 0 < x.val := by scalar_tac
  have py : 0 < y.val := by scalar_tac
  step as ⟨t,ht⟩
  have te : t.val = x.val ||| y.val := by
    rw [ht]; change (x.bv ||| y.bv).toNat = _; rw [BitVec.toNat_or]; rfl
  apply spec_bind (trailing128 t (by rw [te]; exact Nat.pos_of_ne_zero (by simp [Nat.or_eq_zero_iff]; omega)))
  rintro k ⟨tk,lk⟩
  apply spec_bind (trailing128 x px)
  rintro i ⟨ti,li⟩
  step as ⟨a,ha⟩
  rw [Nat.shiftRight_eq_div_pow] at ha
  have ty : ∃ j, twos y.val j := by
    have h := trailing128 y py
    cases he : gcd.trailing_zero_bits y <;> simp [he] at h
    exact ⟨_,h.1⟩
  obtain ⟨j,tj⟩ := ty
  rw [te] at tk
  have eq := common ti tj tk
  obtain ⟨u,eu,ou⟩ := ti
  obtain ⟨v,ev,ov⟩ := tj
  rw [eu,Nat.mul_div_cancel _ (Nat.two_pow_pos _)] at ha
  apply spec_bind (binary_loop a y (by rwa [ha]) py)
  intro g hg
  step as ⟨z,hz⟩
  have law : g.val * 2^k.val = Nat.gcd x.val y.val := by
    rw [hg,ha,eq,eu,ev,restore _ _ _ _ ou ov]
  have bound := Nat.gcd_le_left y.val px
  rw [hz,Nat.shiftLeft_eq,law,Nat.mod_eq_of_lt (by scalar_tac)]

end Verin.Verified
