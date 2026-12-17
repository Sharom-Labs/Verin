module
public import Cedar.Verified.Estimate
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic magnitude.division
namespace Cedar.Verified

theorem concat_digits (r s y u : U128) (x : U64) (hr : r.val < 2^64)
    (hs : s.val = (r.val <<< 64) % U128.size) (hy : y = UScalar.cast .U128 x)
    (hu : u.val = (s ||| y).val) : u.val = r.val*2^64+x.val := by
  have se : s.val = r.val <<< 64 := by
    rw [hs,Nat.mod_eq_of_lt]; rw [Nat.shiftLeft_eq]; scalar_tac
  clear hs
  have h : (s ||| y).val = s.val ||| y.val := by
    change (s.bv ||| y.bv).toNat = _; rw [BitVec.toNat_or]; rfl
  rw [hu,h,se,show y.val = x.val by scalar_tac,← Nat.shiftLeft_add_eq_or_of_lt
    (show x.val < 2^64 by scalar_tac),Nat.shiftLeft_eq]

theorem correct_digit (r : Words) (l s : Usize) (v w q u : U128) (a d h t : Nat)
    (fit : s.val+l.val < r.val.length) (two : 2 ≤ l.val)
    (p : Preview a d h t (digitAt r.val (s.val+l.val-2)) v.val w.val)
    (hq : q.val = t/v.val) (hu : u.val = t%v.val) :
    divide_loop0_loop0 r l v w s q u ⦃ e => Estimate a d e.val ∧ q.val ≤ e.val+2 ⦄ := by
  have size := r.property
  have vl := p.vlt
  have wl := p.wlt
  have vp := p.high
  unfold divide_loop0_loop0
  apply loop.spec_decr_nat (fun (i,_) => i.val) (fun (i,c) => c.val < 2^64 ∧
    t = i.val*v.val + c.val ∧ a < (i.val+1)*d)
  · rintro ⟨i,c⟩ ⟨cb,e,up⟩
    have dec := p.corrections e cb
    simp only [divide_loop0_loop0.body,base_eq]
    simp
    split
    · have bad := p.too_high e (Or.inl (by scalar_tac))
      step as ⟨j,hj⟩
      step as ⟨b,hb⟩
      have eq : i.val = j.val+1 := by scalar_tac
      have next : t = j.val*v.val+b.val := by rw [eq,Nat.succ_mul] at e; omega
      rw [eq] at bad
      clear hj hb
      split
      · simp only [spec_ok]; exact ⟨p.carry next bad (by scalar_tac),by omega⟩
      · simp only [spec_ok]; exact ⟨by scalar_tac,next,bad,by omega⟩
    · have small : i.val < 2^64 := by scalar_tac
      have bound := Nat.mul_le_mul (show i.val ≤ 2^64-1 by omega) (show w.val ≤ 2^64-1 by omega)
      step as ⟨m,hm⟩
      step as ⟨b,hb⟩
      step as ⟨j,hj⟩
      step as ⟨k,hk⟩
      step as ⟨x,hx⟩
      step as ⟨y,hy⟩
      step as ⟨z,hz⟩
      have ze := concat_digits c b y z x cb hb hy hz
      have xe : digitAt r.val (s.val+l.val-2) = x.val := by
        simp [digitAt,← hj,← hk,show k.val < r.val.length by omega,hx]
      clear hb
      split
      · have bad := p.too_high e (Or.inr (by rw [xe]; scalar_tac))
        have ip : 0 < i.val := by by_contra! he; simp [show i.val = 0 by omega] at bad
        step as ⟨n,hn⟩
        step as ⟨b',hb'⟩
        have eq : i.val = n.val+1 := by omega
        have next : t = n.val*v.val+b'.val := by rw [eq,Nat.succ_mul] at e; omega
        rw [eq] at bad
        clear hn hb'
        split
        · simp only [spec_ok]; exact ⟨p.carry next bad (by scalar_tac),by omega⟩
        · simp only [spec_ok]; exact ⟨by scalar_tac,next,bad,by omega⟩
      · simp only [spec_ok]; exact ⟨p.accept e up small (by rw [xe]; scalar_tac),by omega⟩
  · simp only [hq,hu]
    exact ⟨(Nat.mod_lt _ (by omega)).trans vl,(Nat.div_add_mod' _ _).symm,p.start⟩

end Cedar.Verified
