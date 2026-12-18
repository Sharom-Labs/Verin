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

theorem addSignedOk (s t : Bool) (a b : View) (ha : normalized a.val) (hb : normalized b.val)
    {z : Integer} (h : arithmetic.add_signed s a t b = ok z) :
    valid z ∧ value z = signed s (mag a.val) + signed t (mag b.val) := by
  unfold arithmetic.add_signed at h
  split at h
  · rename_i st
    subst st
    obtain ⟨v, hv, h⟩ := bindOk h
    have mv := addOk a b hv
    obtain ⟨hz, e⟩ := okOf (pack_all s v) h
    exact ⟨hz, by cases s <;> simp [signed, e, mv]; omega⟩
  · rename_i ne
    obtain ⟨o, ho, h⟩ := bindOk h
    have oc := okOf (magnitude_compare_spec a b ha hb) ho
    cases o
    · obtain ⟨v, hv, h⟩ := bindOk h
      have mv := (okOf (sub_any b a ha (compare_lt_iff_lt.mp oc.symm).le) hv).2
      obtain ⟨hz, e⟩ := okOf (pack_all t v) h
      exact ⟨hz, by cases s <;> cases t <;> simp [signed, e] at ne ⊢ <;> omega⟩
    · have eq := _root_.compare_eq_iff_eq.mp oc.symm
      simp only [Integer.ZERO, Integer.small] at h
      have := Result.ok_injective h
      subst this
      cases s <;> cases t <;> simp [valid, value, signed, eq] at ne ⊢
    · obtain ⟨v, hv, h⟩ := bindOk h
      have mv := (okOf (sub_any a b hb (compare_gt_iff_gt.mp oc.symm).le) hv).2
      obtain ⟨hz, e⟩ := okOf (pack_all s v) h
      exact ⟨hz, by cases s <;> cases t <;> simp [signed, e] at ne ⊢ <;> omega⟩

theorem wordsOk (x : Integer) (hx : valid x) {p : View × Array U64 1#usize}
    (h : Integer.words x scratch = ok p) : normalized p.1.val ∧ mag p.1.val = (value x).natAbs := by
  rcases x with ⟨i | ⟨b, v⟩⟩
  · have r := okOf (words_spec _ hx (by simp [room])) h
    exact ⟨r.1, r.2.2⟩
  · simp [Integer.words, alloc.vec.Vec.deref] at h
    subst h
    simpa [Slice.from_val, alloc.vec.Vec.val] using (⟨hx.1, by cases b <;> simp [value]⟩ :
      normalized v.val ∧ mag v.val = (value ⟨.Big b v⟩).natAbs)

/-- The integer sum is correct whenever it returns. -/
theorem zSumHolds : Poly.Multivariate.zSumPartial := by
  unfold Poly.Multivariate.zSumPartial
  intro x y z hx hy h
  rcases x with ⟨i | ⟨b, v⟩⟩ <;> rcases y with ⟨j | ⟨c, w⟩⟩
  · exact okOf (add_small_spec i j) h
  all_goals
    simp only [arithmetic.Integer.add] at h
    obtain ⟨s, hs, h⟩ := bindOk h
    obtain ⟨⟨p, q⟩, hp, h⟩ := bindOk h
    simp only [uncurry] at h
    obtain ⟨t, ht, h⟩ := bindOk h
    obtain ⟨⟨p', q'⟩, hp', h⟩ := bindOk h
    simp only [uncurry] at h
    have es := okOf (negative _ hx) hs
    have et := okOf (negative _ hy) ht
    have wp := wordsOk _ hx hp
    have wq := wordsOk _ hy hp'
    have r := addSignedOk s t p p' wp.1 wq.1 h
    refine ⟨r.1, ?_⟩
    rw [r.2, wp.2, wq.2, es, et]

/-- The integer difference is correct whenever it returns. -/
theorem zDifferenceHolds : Poly.Multivariate.zDifferencePartial := by
  unfold Poly.Multivariate.zDifferencePartial
  have flip : ∀ (k : I32) (y : Integer), k.val = (value y).sign →
      signed (k > 0#i32) (value y).natAbs = -value y := by
    intro k y ek
    simp [signed, ek]; split
    · rw [abs_of_nonneg (by omega)]
    · rw [abs_of_nonpos (by omega)]
  intro x y z hx hy h
  rcases x with ⟨i | ⟨b, v⟩⟩ <;> rcases y with ⟨j | ⟨c, w⟩⟩
  · exact okOf (subtract_small_spec i j) h
  all_goals
    simp only [arithmetic.Integer.subtract] at h
    obtain ⟨k, hk, h⟩ := bindOk h
    obtain ⟨s, hs, h⟩ := bindOk h
    obtain ⟨⟨p, q⟩, hp, h⟩ := bindOk h
    simp only [uncurry] at h
    obtain ⟨⟨p', q'⟩, hp', h⟩ := bindOk h
    simp only [uncurry] at h
    have ek := okOf (signum_spec _ hy) hk
    have es := okOf (negative _ hx) hs
    have wp := wordsOk _ hx hp
    have wq := wordsOk _ hy hp'
    have r := addSignedOk s (k > 0#i32) p p' wp.1 wq.1 h
    refine ⟨r.1, ?_⟩
    rw [r.2, wp.2, wq.2, es, flip k _ ek, sub_eq_add_neg]

namespace Poly.Multivariate

/-- Sparse integer addition meets its contract unconditionally. -/
theorem zAdd (n : Nat) (o : Order) (a b : ZS) : zAddSpec n o a b := zAddOfSum n o a b zSumHolds

/-- Sparse integer subtraction meets its contract unconditionally. -/
theorem zSubtract (n : Nat) (o : Order) (a b : ZS) : zSubtractSpec n o a b :=
  zSubtractOfDifference n o a b zDifferenceHolds

/-- Integer schoolbook multiplication needs only partial correctness of the
coefficient product. -/
theorem zMultiplyOfProduct (n : Nat) (o : Order) (a b : ZS) (run : Exec)
    (prod : zProductPartial run) : zMultiplySpec n o a b run :=
  zMultiplyOfSumProduct n o a b run zSumHolds prod

end Poly.Multivariate

end Cedar.Verified
