module
public import Verin.Verified.Limbs
@[expose] public section
open Aeneas Std Result WP verin_arithmetic magnitude.multiplication
namespace Verin.Verified

/-- Unwritten words at and above the next final carry slot. -/
def clearFrom (xs : List U64) (k : Nat) := ∀ j, k ≤ j → ∀ h : j < xs.length, xs[j].val = 0

theorem clear_set (xs : List U64) (k i : Nat) (d : U64) (h : i < k) (hc : clearFrom xs k) :
    clearFrom (xs.set i d) k := by
  intro j hj hj'
  rw [List.getElem_set_ne (by omega)]
  exact hc _ hj _

theorem mag_set (xs : List U64) (i : Nat) (d : U64) (h : i < xs.length) :
    mag (xs.set i d) + xs[i].val * 2^(64*i) = mag xs + d.val * 2^(64*i) := by
  suffices ∀ n, i < n → n ≤ xs.length →
      low (xs.set i d) n + xs[i].val * 2^(64*i) = low xs n + d.val * 2^(64*i) by
    simpa [mag] using this xs.length h le_rfl
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro lo hi
    rw [low_succ _ _ (by simp; omega),low_succ _ _ hi]
    by_cases eq : i = n
    · subst n
      have p := low_prefix (xs.set i d) i
      rw [List.take_set_of_le (by omega),low_prefix] at p
      rw [List.getElem_set_self,p]; omega
    · rw [List.getElem_set_ne eq]
      specialize ih (by omega) (by omega); omega

theorem row_spec (a : View) (v : Words) (r : Usize) (f : U128)
    (fit : r.val + a.val.length < v.val.length) (hf : f.val < 2^64)
    (hc : clearFrom v.val (r.val + a.val.length)) :
    schoolbook_loop0_loop0 a v r f 0#u128 0#usize ⦃ p =>
      p.1.val.length = v.val.length ∧ clearFrom p.1.val (r.val + a.val.length) ∧ p.2.val < 2^64 ∧
      mag p.1.val + p.2.val * 2^(64*(r.val+a.val.length)) =
        mag v.val + mag a.val * f.val * 2^(64*r.val) ⦄ := by
  have size := v.property
  unfold schoolbook_loop0_loop0
  apply loop.spec_decr_nat (fun (_,_,i) => a.val.length - i.val)
    (fun (w,c,i) => i.val ≤ a.val.length ∧ w.val.length = v.val.length ∧
      clearFrom w.val (r.val + a.val.length) ∧ c.val < 2^64 ∧
      mag w.val + c.val * 2^(64*(r.val+i.val)) = mag v.val + low a.val i.val * f.val * 2^(64*r.val))
  · rintro ⟨w,c,i⟩ ⟨hi,hw,clear,hc',e⟩
    simp only [schoolbook_loop0_loop0.body]
    split
    · have lt : i.val < a.val.length := by scalar_tac
      step as ⟨x,hx⟩
      step as ⟨y,hy⟩
      have bound := Nat.mul_le_mul (show y.val ≤ 2^64-1 by scalar_tac) (show f.val ≤ 2^64-1 by omega)
      step as ⟨p,hp⟩
      step as ⟨j,hj⟩
      step as ⟨old,ho⟩
      step as ⟨o,oh⟩
      step as ⟨s,hs⟩
      step as ⟨t,ht⟩
      step as ⟨_,back,_,hb⟩
      step as ⟨d,hd⟩
      step as ⟨k,hk⟩
      step as ⟨l,hl⟩
      rw [Nat.shiftRight_eq_div_pow] at hk
      have digit : d.val + k.val * 2^64 = x.val * f.val + old.val + c.val := by
        have eq : y.val = x.val := by scalar_tac
        rw [← eq]; scalar_tac
      have changed := mag_set w.val j.val d (by omega)
      rw [← ho,hj] at changed
      have mul := congrArg (fun m => m * 2^(64*(r.val+i.val))) digit
      have next : 2^(64*(r.val+l.val)) = 2^64 * 2^(64*(r.val+i.val)) := by
        rw [← pow_add]; congr 1; omega
      have term : x.val * 2^(64*i.val) * f.val * 2^(64*r.val) =
          x.val * f.val * 2^(64*(r.val+i.val)) := by rw [Nat.mul_add,pow_add]; ring
      simp only [Nat.add_mul] at mul
      simp [hb,hw]
      refine ⟨by omega,clear_set _ _ _ _ (by omega) clear,by scalar_tac,?_,by omega⟩
      rw [hj,next,← Nat.mul_assoc k.val,hl,low_succ _ _ lt,← hx,Nat.add_mul,Nat.add_mul,term]
      omega
    · have eq : i.val = a.val.length := by scalar_tac
      rw [eq] at e
      simp only [spec_ok]; exact ⟨hw,clear,hc',e⟩
  · simp [hc,low]

end Verin.Verified
