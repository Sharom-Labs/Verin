module
public import Cedar.Verified.Signed
public import Cedar.Verified.Poly.Merge

/-! Partial correctness of the integer sum and difference: whenever they
    return a value it is right, with no limb-count assumption. An overlong
    same-sign sum fails on the `len + 1` capacity; subtraction never needs
    the extra limb. -/
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer magnitude.addition
namespace Cedar.Verified

private theorem okOf {α : Type} {x : Result α} {p : α → Prop} (s : x ⦃ p ⦄) {y : α}
    (h : x = ok y) : p y := by
  rw [h] at s
  simpa [WP.spec_ok] using s

private theorem bindOk {α β : Type} {x : Result α} {k : α → Result β} {y : β}
    (h : Aeneas.Std.bind x k = ok y) : ∃ a, x = ok a ∧ k a = ok y := by
  cases x <;> simp_all

theorem sub_loop_any (a b : View) (hlen : b.val.length ≤ a.val.length)
    (hmag : mag b.val ≤ mag a.val) (room : a.val.length ≤ Usize.max)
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

theorem sub_any (a b : View) (hb : normalized b.val) (hmag : mag b.val ≤ mag a.val) :
    magnitude.addition.subtract a b ⦃ v => normalized v.val ∧ mag v.val + mag b.val = mag a.val ⦄ := by
  have hlen : b.val.length ≤ a.val.length := by
    by_contra! h; exact Nat.not_lt_of_le hmag (shorter h hb)
  unfold magnitude.addition.subtract
  dsimp only
  apply spec_bind (sub_loop_any a b hlen hmag (by scalar_tac) _ (by simp [alloc.vec.Vec.with_capacity]))
  intro w hw
  apply spec_mono (trim_all w)
  rintro z ⟨hn,e⟩; exact ⟨hn,by rw [e,hw]⟩

theorem addOk (a b : View) {v : Words} (h : magnitude.addition.add a b = ok v) :
    mag v.val = mag a.val + mag b.val := by
  have h0 := h
  unfold magnitude.addition.add at h
  have room : a.val.length < Usize.max ∧ b.val.length < Usize.max := by
    by_cases c : Slice.len a ≥ Slice.len b
    · simp only [c, ite_true, bind_ok, uncurry] at h
      obtain ⟨k, hk, _⟩ := bindOk h
      have e := UScalar.add_equiv (Slice.len a) 1#usize
      rw [hk] at e
      have : a.val.length < Usize.max := by
        have := e.1; simp [Usize.max, Usize.numBits] at this ⊢; scalar_tac
      exact ⟨this, by scalar_tac⟩
    · simp only [c, ite_false, bind_ok, uncurry] at h
      obtain ⟨k, hk, _⟩ := bindOk h
      have e := UScalar.add_equiv (Slice.len b) 1#usize
      rw [hk] at e
      have : b.val.length < Usize.max := by
        have := e.1; simp [Usize.max, Usize.numBits] at this ⊢; scalar_tac
      exact ⟨by scalar_tac, this⟩
  exact okOf (add_spec a b room.1 room.2) h0

end Cedar.Verified
