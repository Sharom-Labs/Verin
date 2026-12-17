module
public import Cedar.Verified.Denormalize
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic magnitude.division
namespace Cedar.Verified

theorem clear_bound {xs : List U64} {n : Nat} (h : mag xs < weight n) : clearFrom xs n := by
  intro j hj inb
  have le := low_le xs (j+1)
  rw [low_succ _ _ inb] at le
  by_contra! ne
  have := Nat.le_trans (weight_mono hj) (Nat.le_mul_of_pos_left (weight j) (Nat.pos_of_ne_zero ne))
  unfold weight at *; omega

theorem low_clear {xs : List U64} {n : Nat} (h : clearFrom xs n) : mag xs = low xs n := by
  suffices ∀ m ≥ n, low xs m = low xs n by
    rw [← low_extra xs (max xs.length n) (by omega)]; exact this _ (by omega)
  intro m hm
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    by_cases lt : m < xs.length
    · rw [low_succ _ _ lt,h _ hm _,ih]; simp
    · rw [low_extra _ _ (by omega),low_extra _ m (by omega) |>.symm,ih]

theorem window_top {xs : List U64} {n : Nat} (hn : n < xs.length) (h : clearFrom xs (n+1)) :
    mag xs = low xs n + xs[n].val * weight n := by
  rw [low_clear h,low_succ _ _ hn]; rfl

theorem add_back (d r : Words) (l s : Usize) (len : l.val = d.val.length)
    (fit : s.val+l.val < r.val.length) (clear : clearFrom r.val (s.val+l.val+1)) :
    divide_loop0_loop2 d r l s 0#usize 0#u128 ⦃ p => p.1.val.length = r.val.length ∧
      clearFrom p.1.val (s.val+l.val+1) ∧ p.2.val ≤ 1 ∧
      mag p.1.val + p.2.val * weight (s.val+l.val) = mag r.val + mag d.val * weight s.val ⦄ := by
  have size := r.property
  unfold divide_loop0_loop2
  apply loop.spec_decr_nat (fun (_,i,_) => l.val-i.val) (fun (w,i,c) =>
    i.val ≤ l.val ∧ w.val.length = r.val.length ∧ clearFrom w.val (s.val+l.val+1) ∧ c.val ≤ 1 ∧
    mag w.val + c.val * weight (s.val+i.val) = mag r.val + low d.val i.val * weight s.val)
  · rintro ⟨w,i,c⟩ ⟨hi,lw,hc,cb,e⟩
    simp only [divide_loop0_loop2.body]
    split
    · have lt : i.val < l.val := by scalar_tac
      step as ⟨j,hj⟩
      step as ⟨x,hx⟩
      step as ⟨a,ha⟩
      step as ⟨y,hy⟩
      step as ⟨b,hb⟩
      step as ⟨u,hu⟩
      step as ⟨v,hv⟩
      step as ⟨_,back,_,hb'⟩
      step as ⟨z,hz⟩
      step as ⟨k,hk⟩
      step as ⟨t,ht⟩
      rw [Nat.shiftRight_eq_div_pow] at hk
      have digit : z.val + k.val * 2^64 = x.val + y.val + c.val := by scalar_tac
      have ch := mag_set w.val j.val z (by omega)
      rw [← hx] at ch
      change _ + x.val * weight j.val = _ + z.val * weight j.val at ch
      simp only [hb',alloc.vec.Vec.set_val_eq,List.length_set]
      refine ⟨by omega,lw,clear_set _ _ _ _ (by omega) hc,by scalar_tac,?_,by omega⟩
      rw [ht,← Nat.add_assoc,← hj,weight_add,low_succ _ _ (by omega),← hy]
      rw [← hj] at e
      apply Nat.add_right_cancel (m := x.val * weight j.val)
      change mag _ + k.val * (weight j.val * 2^64) + _ = _ + (low d.val i.val + y.val * weight i.val) * _ + _
      calc
        _ = (mag (w.val.set j.val z) + x.val * weight j.val) + k.val * 2^64 * weight j.val := by ring
        _ = mag w.val + (z.val + k.val*2^64)*weight j.val := by rw [ch]; ring
        _ = (mag w.val + c.val * weight j.val) + (x.val+y.val)*weight j.val := by rw [digit]; ring
        _ = _ := by rw [e,hj,weight_add]; ring
    · have eq : i.val = l.val := by scalar_tac
      simp only [spec_ok]; exact ⟨lw,hc,cb,by rw [eq,len] at e; rw [len]; exact e⟩
  · simp [clear,low]

end Cedar.Verified
