module
public import Verin.Verified.Exp.Product
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Exp
open Enclosure

open fixed

/-- A zero size gain (near the edge of the trig interval) is allowed:
    the accumulated log-factorial alone advances at least once per step. -/
theorem terms_general (u w : U64) (su : u.val ≤ 2*limit)
    (hw : 0 < w.val) (sw : w.val ≤ 2*limit) : taylor_length u w
    ⦃ n => 0 < n.val ∧ n.val ≤ w.val+1 ∧ (0 < u.val → n.val ≤ w.val) ∧ 2^w.val ≤ 2^(u.val*n.val) * n.val.factorial ⦄ := by
  have lim := limit_eq
  unfold taylor_length taylor_length_loop
  apply loop.spec_decr_nat (fun (l,_,_,_) => w.val+1-l.val) (fun (l,f,t,n) =>
    0 < l.val ∧ l.val ≤ w.val+1 ∧ (0 < u.val → l.val ≤ w.val) ∧ l.val ≤ f.val+1 ∧ f.val ≤ 2*w.val+2 ∧ 2^f.val ≤ l.val.factorial ∧
    2^t.val ≤ l.val ∧ n.val = 2^t.val*2 ∧ l.val < n.val)
  · rintro ⟨l,f,t,n⟩ ⟨pl,sl,lu,lf,sf,pf,pt,en,lt⟩; simp only [taylor_length_loop.body]
    have prod := Nat.mul_le_mul (sl.trans (Nat.add_le_add_right sw 1)) su; rw [lim] at prod
    step as ⟨a,ha⟩; step as ⟨b,hb⟩; split
    · have small : l.val*u.val+f.val < w.val := by scalar_tac
      have gain : 0 < u.val → l.val < w.val := by intro hu; have := Nat.le_mul_of_pos_right l.val hu; omega
      have tl := Nat.lt_two_pow_self (n := t.val)
      step as ⟨j,hj⟩; split
      · rename_i e; have ej : j.val = n.val := by rw [e]
        step as ⟨r,hr⟩; step as ⟨v,hv⟩; step as ⟨d,hd⟩
        have rb : 2^r.val = j.val := by rw [hr,pow_succ,← en,ej]
        refine ⟨by omega,by omega,by omega,by omega,by omega,?_,rb.le,by omega,by omega,by omega⟩
        rw [hd,pow_add,rb,hj,Nat.factorial_succ,Nat.mul_comm]; gcongr
      · have ne : j.val ≠ n.val := by scalar_tac
        have pt' : 0 < t.val := by by_contra! h; rw [show t.val = 0 by omega,pow_zero] at en; omega
        step as ⟨d,hd⟩
        refine ⟨by omega,by omega,by omega,by omega,by omega,?_,by omega,en,by omega,by omega⟩
        rw [hd,pow_add,hj,Nat.factorial_succ,Nat.mul_comm]; exact Nat.mul_le_mul (by omega) pf
    · refine (spec_ok _).mpr ⟨pl,sl,lu,?_⟩
      apply _root_.le_trans _ (Nat.mul_le_mul_left _ pf); rw [← pow_add]; apply Nat.pow_le_pow_right (by decide)
      rw [Nat.mul_comm]; scalar_tac
  · simp; omega

theorem terms (u w : U64) (hu : 0 < u.val) (su : u.val ≤ 2*limit)
    (hw : 0 < w.val) (sw : w.val ≤ 2*limit) : taylor_length u w
    ⦃ n => 0 < n.val ∧ n.val ≤ w.val ∧ 2^w.val ≤ 2^(u.val*n.val) * n.val.factorial ⦄ := by
  apply spec_mono (terms_general u w su hw sw); rintro n ⟨p,_,h,t⟩; exact ⟨p,h hu,t⟩
end Verin.Verified.Exp
