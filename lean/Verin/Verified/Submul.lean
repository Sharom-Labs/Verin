module
public import Verin.Verified.Window
@[expose] public section
open Aeneas Std Result WP verin_arithmetic magnitude.division
namespace Verin.Verified

theorem base_eq : magnitude.LIMB_BASE = ok 18446744073709551616#u128 := by
  unfold magnitude.LIMB_BASE; rfl

theorem sub_at (w : Words) (j : Usize) (x t : U128) (inb : j.val < w.val.length)
    (hx : x.val < 2^64) (ht : t.val ≤ 2^64) :
    (if x >= t then do
      let u ← x - t
      let (_,back) ← w.index_mut_usize j
      let z ← lift (UScalar.cast .U64 u)
      ok (back z,0#u128)
    else do
      let b ← magnitude.LIMB_BASE
      let u ← x + b
      let v ← u - t
      let (_,back) ← w.index_mut_usize j
      let z ← lift (UScalar.cast .U64 v)
      ok (back z,1#u128)) ⦃ p => p.2.val ≤ 1 ∧ ∃ z : U64, p.1.val = w.val.set j.val z ∧
        z.val + t.val = x.val + p.2.val * 2^64 ⦄ := by
  split
  · step; step as ⟨_,back,_,hb⟩; step as ⟨z,hz⟩
    exact ⟨by decide,z,by simp [hb],by scalar_tac⟩
  · rw [base_eq]; simp
    step; step; step as ⟨_,back,_,hb⟩; step as ⟨z,hz⟩
    exact ⟨by decide,z,by simp [hb],by scalar_tac⟩

theorem submul_update (w w' r u c b k f x y z q a t : Nat)
    (old : w + q*u*t = r + (c+b)*a) (ch : w' + x*a = w + z*a)
    (digit : z + q*y + c + b = x + (k+f)*2^64) :
    w' + q*(u*t+y*a) = r + (k+f)*(a*2^64) := by
  have mul := congrArg (fun m => m*a) digit
  dsimp at mul
  apply Nat.add_right_cancel (m := x*a+(c+b)*a)
  calc
    _ = (w'+x*a) + q*u*t + (q*y+c+b)*a := by ring
    _ = (w+q*u*t) + (z+q*y+c+b)*a := by rw [ch]; ring
    _ = _ := by rw [old,mul]; ring

theorem submul (d r : Words) (l s : Usize) (q : U128) (len : l.val = d.val.length)
    (fit : s.val+l.val < r.val.length) (clear : clearFrom r.val (s.val+l.val+1)) (qb : q.val < 2^64) :
    divide_loop0_loop1 d r l s q 0#u128 0#u128 0#usize ⦃ p => p.1.val.length = r.val.length ∧
      clearFrom p.1.val (s.val+l.val+1) ∧ p.2.1.val + p.2.2.val ≤ 2^64 ∧
      mag p.1.val + q.val * mag d.val * weight s.val = mag r.val + (p.2.1.val+p.2.2.val) * weight (s.val+l.val) ⦄ := by
  have size := r.property
  unfold divide_loop0_loop1
  apply loop.spec_decr_nat (fun (_,_,_,i) => l.val-i.val) (fun (w,c,b,i) =>
    i.val ≤ l.val ∧ w.val.length = r.val.length ∧ clearFrom w.val (s.val+l.val+1) ∧ c.val < 2^64 ∧ b.val ≤ 1 ∧
    mag w.val + q.val * low d.val i.val * weight s.val = mag r.val + (c.val+b.val) * weight (s.val+i.val))
  · rintro ⟨w,c,b,i⟩ ⟨hi,lw,hc,cb,bb,e⟩
    simp only [divide_loop0_loop1.body]
    split
    · have lt : i.val < l.val := by scalar_tac
      step as ⟨y,hy⟩
      step as ⟨v,hv⟩
      have bound := Nat.mul_le_mul (show q.val ≤ 2^64-1 by omega) (show v.val ≤ 2^64-1 by scalar_tac)
      step as ⟨m,hm⟩
      step as ⟨p,hp⟩
      step as ⟨k,hk⟩
      step as ⟨a,ha⟩
      step as ⟨g,hg⟩
      step as ⟨t,ht⟩
      step as ⟨j,hj⟩
      step as ⟨x,hx⟩
      step as ⟨u,hu⟩
      rw [Nat.shiftRight_eq_div_pow] at hk
      apply spec_bind (sub_at w j u t (by omega) (by scalar_tac) (by scalar_tac))
      rintro ⟨w',f⟩ ⟨fb,z,hw',hz⟩
      simp only at fb hw' hz
      step as ⟨i',hi'⟩
      have digit : z.val + q.val*y.val + c.val + b.val = x.val + (k.val+f.val)*2^64 := by
        rw [← show v.val = y.val by scalar_tac]; scalar_tac
      refine ⟨by omega,by simp [hw',lw],by rw [hw']; exact clear_set _ _ _ _ (by omega) hc,
        by scalar_tac,fb,?_,by omega⟩
      have ch := mag_set w.val j.val z (by omega)
      rw [← hx] at ch
      rw [← hj] at e
      rw [hi',← Nat.add_assoc,← hj,weight_add,low_succ _ _ (by omega),← hy,hw',Nat.mul_assoc q.val,
        Nat.add_mul,Nat.mul_assoc y.val]
      change mag _ + q.val * (_ + y.val * (weight i.val * weight s.val)) = _
      rw [← weight_add,Nat.add_comm i.val,← hj]
      exact submul_update _ _ _ _ _ _ _ _ _ _ _ _ _ _ e ch digit
    · have eq : i.val = l.val := by scalar_tac
      simp only [spec_ok]; exact ⟨lw,hc,by omega,by rw [eq,len] at e; rw [len]; exact e⟩
  · simp [clear,low]

end Verin.Verified
