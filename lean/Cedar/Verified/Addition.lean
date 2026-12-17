module
public import Cedar.Verified.Limbs
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer magnitude.addition
namespace Cedar.Verified

/-- Fetch an implicit zero above the shorter operand. -/
theorem add_digit (s : View) (i : Usize) (c : U128) (hc : c.val ≤ 2^64) :
    (if i < s.len then do
       let a ← s.index_usize i
       let b ← lift (UScalar.cast .U128 a)
       c + b
     else ok c) ⦃ t => t.val = c.val + (s.val[i.val]?.getD 0#u64).val ⦄ := by
  split
  · step as ⟨a,ha⟩
    step as ⟨b,hb⟩
    step as ⟨t,ht⟩
    simp [show i.val < s.val.length by scalar_tac]; scalar_tac
  · simp [List.getElem?_eq_none (show s.val.length ≤ i.val by scalar_tac)]

theorem add_loop_spec (a b : View) (hlen : b.val.length ≤ a.val.length)
    (room : a.val.length < Usize.max) (v : Words) (hv : v.val = []) :
    add_loop a b v 0#u128 0#usize ⦃ r => r.1.val.length = a.val.length ∧ r.2.val ≤ 1 ∧
      mag r.1.val + r.2.val * 2^(64*a.val.length) = mag a.val + mag b.val ⦄ := by
  unfold add_loop
  apply loop.spec_decr_nat (fun (_,_,i) => a.val.length - i.val)
    (fun (w,c,i) => i.val ≤ a.val.length ∧ w.val.length = i.val ∧ c.val ≤ 1 ∧
      mag w.val + c.val * 2^(64*i.val) = low a.val i.val + low b.val i.val)
  · rintro ⟨w,c,i⟩ ⟨hi,hw,hc,e⟩
    simp only [add_loop.body]
    split
    · have lt : i.val < a.val.length := by scalar_tac
      step as ⟨x,hx⟩
      step as ⟨y,hy⟩
      step as ⟨z,hz⟩
      apply spec_bind (add_digit b i z (by scalar_tac))
      intro t ht
      step as ⟨d,hd⟩
      step as ⟨u,hu⟩
      step as ⟨k,hk⟩
      step as ⟨j,hj⟩
      rw [Nat.shiftRight_eq_div_pow] at hk
      have digit : d.val + k.val * 2^64 = x.val + c.val + (b.val[i.val]?.getD 0#u64).val := by scalar_tac
      refine ⟨by omega, by simp [hu,hw,hj], by scalar_tac, ?_, by omega⟩
      rw [hu,mag_push,hw,hj,low_succ _ _ lt,← hx, low, Nat.mul_succ,pow_add]
      have mul := congrArg (fun m => m * 2^(64*i.val)) digit
      simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2^64) _] at mul
      omega
    · have eq : i.val = a.val.length := by scalar_tac
      rw [eq,low_extra _ _ hlen] at e
      simp only [spec_ok]; exact ⟨by omega,hc,e⟩
  · simp [hv,mag,low]

theorem add_ordered (a b : View) (hlen : b.val.length ≤ a.val.length)
    (room : a.val.length < Usize.max) :
    (do let n ← a.len + 1#usize
        let (w,c) ← add_loop a b (alloc.vec.Vec.with_capacity U64 n) 0#u128 0#usize
        if c != 0#u128 then
          let d ← lift (UScalar.cast .U64 c)
          w.push d
        else ok w) ⦃ v => v.val.length ≤ max a.val.length b.val.length + 1 ∧
      mag v.val = mag a.val + mag b.val ⦄ := by
  step as ⟨n,hn⟩
  apply spec_bind (add_loop_spec a b hlen room _ (by simp [alloc.vec.Vec.with_capacity]))
  rintro ⟨w,c⟩ ⟨hw,hc,e⟩
  dsimp only at *
  simp
  split
  · rename_i h; simp only [spec_ok]; exact ⟨by omega,by simpa [h] using e⟩
  · step as ⟨d,hd⟩
    step as ⟨u,hu⟩
    have eq : d.val = c.val := by scalar_tac
    exact ⟨by simp [hu]; omega,by rw [hu,mag_push,hw,eq,e]⟩


theorem add_size (a b : View) (ha : a.val.length < Usize.max) (hb : b.val.length < Usize.max) :
    magnitude.addition.add a b ⦃ v => v.val.length ≤ max a.val.length b.val.length + 1 ∧
      mag v.val = mag a.val + mag b.val ⦄ := by
  unfold magnitude.addition.add
  dsimp only
  split
  · simpa using add_ordered a b (by scalar_tac) ha
  · rw [Nat.add_comm (mag a.val),max_comm a.val.length]
    simpa using add_ordered b a (by scalar_tac) hb

/-- One column of the borrow chain, including both branches of the
    extracted comparison. The new borrow has weight 2^64. -/
theorem borrow_step (w : Words) (x t : U128) (hw : w.val.length < Usize.max)
    (hx : x.val < 2^64) (ht : t.val ≤ 2^64) :
    (if x >= t then do
      let m ← x - t
      let d ← lift (UScalar.cast .U64 m)
      let u ← w.push d
      ok (u,0#u128)
    else do
      let b ← magnitude.LIMB_BASE
      let l ← x + b
      let m ← l - t
      let d ← lift (UScalar.cast .U64 m)
      let u ← w.push d
      ok (u,1#u128)) ⦃ r => r.2.val ≤ 1 ∧ ∃ d : U64, r.1.val = w.val ++ [d] ∧
        d.val + t.val = x.val + r.2.val * 2^64 ⦄ := by
  split
  · step; step as ⟨d,hd⟩; step as ⟨u,hu⟩
    exact ⟨by decide,d,hu,by scalar_tac⟩
  · have base : magnitude.LIMB_BASE = ok 18446744073709551616#u128 := by
      unfold magnitude.LIMB_BASE; rfl
    rw [base]
    simp
    step; step; step as ⟨d,hd⟩; step as ⟨u,hu⟩
    exact ⟨by decide,d,hu,by scalar_tac⟩

theorem sub_loop_spec (a b : View) (hlen : b.val.length ≤ a.val.length)
    (hmag : mag b.val ≤ mag a.val) (room : a.val.length < Usize.max)
    (v : Words) (hv : v.val = []) :
    subtract_loop a b v 0#u128 0#usize ⦃ w => mag w.val + mag b.val = mag a.val ⦄ := by
  unfold subtract_loop
  apply loop.spec_decr_nat (fun (_,_,i) => a.val.length - i.val)
    (fun (w,c,i) => i.val ≤ a.val.length ∧ w.val.length = i.val ∧ c.val ≤ 1 ∧
      mag w.val + low b.val i.val = low a.val i.val + c.val * 2^(64*i.val))
  · rintro ⟨w,c,i⟩ ⟨hi,hw,hc,e⟩
    simp only [subtract_loop.body]
    split
    · have lt : i.val < a.val.length := by scalar_tac
      apply spec_bind (add_digit b i c (by omega))
      intro t ht
      step as ⟨x,hx⟩
      step as ⟨y,hy⟩
      apply spec_bind (borrow_step w y t (by omega) (by scalar_tac) (by scalar_tac))
      rintro ⟨u,k⟩ ⟨hk,d,hu,hd⟩
      simp only at hk hu hd
      step as ⟨j,hj⟩
      refine ⟨by omega, by simp [hu,hw,hj], hk, ?_, by omega⟩
      rw [hu,mag_push,hw,hj,low_succ _ _ lt,← hx, low, Nat.mul_succ,pow_add]
      rw [ht,show y.val = x.val by scalar_tac] at hd
      have mul := congrArg (fun m => m * 2^(64*i.val)) hd
      simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2^64) _] at mul
      omega
    · have eq : i.val = a.val.length := by scalar_tac
      rw [eq,low_extra _ _ hlen,← show mag a.val = low a.val a.val.length from rfl] at e
      simp only [spec_ok]
      by_cases zero : c.val = 0
      · simpa [zero] using e
      have bound := low_bound w.val _ (Nat.le_refl _)
      change mag w.val < _ at bound
      rw [hw,eq] at bound
      have := Nat.le_mul_of_pos_left (2^(64*a.val.length)) (show 0 < c.val by omega)
      omega
  · simp [hv,mag,low]

theorem sub_normal (a b : View) (hb : normalized b.val) (hmag : mag b.val ≤ mag a.val)
    (room : a.val.length < Usize.max) :
    magnitude.addition.subtract a b ⦃ v => normalized v.val ∧ mag v.val + mag b.val = mag a.val ⦄ := by
  have hlen : b.val.length ≤ a.val.length := by
    by_contra! h; exact Nat.not_lt_of_le hmag (shorter h hb)
  unfold magnitude.addition.subtract
  dsimp only
  apply spec_bind (sub_loop_spec a b hlen hmag room _ (by simp [alloc.vec.Vec.with_capacity]))
  intro w hw
  apply spec_mono (trim_all w)
  rintro z ⟨hn,e⟩; exact ⟨hn,by rw [e,hw]⟩

theorem add_spec (a b : View) (ha : a.val.length < Usize.max) (hb : b.val.length < Usize.max) :
    magnitude.addition.add a b ⦃ v => mag v.val = mag a.val + mag b.val ⦄ := by
  apply spec_mono (add_size a b ha hb); exact fun _ h => h.2

theorem sub_spec (a b : View) (hb : normalized b.val) (hmag : mag b.val ≤ mag a.val)
    (room : a.val.length < Usize.max) :
    magnitude.addition.subtract a b ⦃ v => mag v.val + mag b.val = mag a.val ⦄ := by
  apply spec_mono (sub_normal a b hb hmag room); exact fun _ h => h.2

end Cedar.Verified
