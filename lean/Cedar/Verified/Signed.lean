module
public import Cedar.Verified.Addition
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer
namespace Cedar.Verified

theorem add_signed (s t : Bool) (a b : View) (ha : normalized a.val) (hb : normalized b.val)
    (ra : a.val.length < Usize.max) (rb : b.val.length < Usize.max) :
    arithmetic.add_signed s a t b ⦃ z => valid z ∧
      value z = signed s (mag a.val) + signed t (mag b.val) ⦄ := by
  unfold arithmetic.add_signed
  split
  · subst t
    apply spec_bind (add_spec a b ra rb)
    intro v hv
    apply spec_mono (pack_all s v)
    rintro z ⟨hz,e⟩
    exact ⟨hz,by cases s <;> simp [signed,e,hv]; omega⟩
  · rename_i ne
    apply spec_bind (magnitude_compare_spec a b ha hb)
    intro o h
    cases o
    · apply spec_bind (sub_spec b a ha (compare_lt_iff_lt.mp h.symm).le rb)
      intro v hv
      apply spec_mono (pack_all t v)
      rintro z ⟨hz,e⟩
      exact ⟨hz,by cases s <;> cases t <;> simp [signed,e] at ne ⊢ <;> omega⟩
    · have eq := _root_.compare_eq_iff_eq.mp h.symm
      cases s <;> cases t <;> simp [Integer.ZERO,Integer.small,valid,value,signed,eq] at ne ⊢
    · apply spec_bind (sub_spec a b hb (compare_gt_iff_gt.mp h.symm).le ra)
      intro v hv
      apply spec_mono (pack_all s v)
      rintro z ⟨hz,e⟩
      exact ⟨hz,by cases s <;> cases t <;> simp [signed,e] at ne ⊢ <;> omega⟩

theorem negative (x : Integer) (hx : valid x) :
    Integer.is_negative x ⦃ b => signed b (value x).natAbs = value x ⦄ := by
  rcases x with ⟨i | ⟨b,v⟩⟩
  · simp [Integer.is_negative,signed,value]; split
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]
  · cases b <;> simp [Integer.is_negative,signed,value]

theorem finish (s t : Bool) (v w : Words) (hv : normalized v.val) (hw : normalized w.val)
    (rv : v.val.length < Usize.max) (rw : w.val.length < Usize.max) :
    arithmetic.add_signed s v.deref t w.deref ⦃ z => valid z ∧
      value z = signed s (mag v.val) + signed t (mag w.val) ⦄ := by
  simpa [alloc.vec.Vec.deref] using add_signed s t v.deref w.deref
    (by simpa [alloc.vec.Vec.deref] using hv) (by simpa [alloc.vec.Vec.deref] using hw)
    (by simpa [alloc.vec.Vec.deref] using rv) (by simpa [alloc.vec.Vec.deref] using rw)

theorem add_general (x y : Integer) (hx : valid x) (hy : valid y) (rx : room x) (ry : room y) :
    (do let s ← Integer.is_negative x
        let v ← Integer.magnitude x
        let t ← Integer.is_negative y
        let w ← Integer.magnitude y
        arithmetic.add_signed s v.deref t w.deref)
      ⦃ z => valid z ∧ value z = value x + value y ⦄ := by
  apply spec_bind (negative x hx)
  intro s hs
  apply spec_bind (unpack x hx rx)
  rintro v ⟨hv,rv,ev⟩
  apply spec_bind (negative y hy)
  intro t ht
  apply spec_bind (unpack y hy ry)
  rintro w ⟨hw,rw,ew⟩
  simpa only [ev,ew,hs,ht] using finish s t v w hv hw rv rw

theorem sub_general (x y : Integer) (hx : valid x) (hy : valid y) (rx : room x) (ry : room y) :
    (do let i ← Integer.signum y
        let s ← Integer.is_negative x
        let v ← Integer.magnitude x
        let w ← Integer.magnitude y
        arithmetic.add_signed s v.deref (i > 0#i32) w.deref)
      ⦃ z => valid z ∧ value z = value x - value y ⦄ := by
  apply spec_bind (signum_spec y hy)
  intro i hi
  apply spec_bind (negative x hx)
  intro s hs
  apply spec_bind (unpack x hx rx)
  rintro v ⟨hv,rv,ev⟩
  apply spec_bind (unpack y hy ry)
  rintro w ⟨hw,rw,ew⟩
  have ht : signed (i > 0#i32) (value y).natAbs = -value y := by
    simp [signed,hi]; split
    · rw [abs_of_nonneg (by omega)]
    · rw [abs_of_nonpos (by omega)]
  simpa only [ev,ew,hs,ht,sub_eq_add_neg] using finish s (i > 0#i32) v w hv hw rv rw

@[step] theorem integer_add_spec (x y : Integer) (hx : valid x) (hy : valid y)
    (rx : room x) (ry : room y) : arithmetic.Integer.add x y
    ⦃ z => valid z ∧ value z = value x + value y ⦄ := by
  rcases x with ⟨i | ⟨b,v⟩⟩ <;> rcases y with ⟨j | ⟨c,w⟩⟩
  · exact add_small_spec i j
  all_goals simp only [arithmetic.Integer.add]; exact add_general _ _ hx hy rx ry

@[step] theorem integer_subtract_spec (x y : Integer) (hx : valid x) (hy : valid y)
    (rx : room x) (ry : room y) : arithmetic.Integer.subtract x y
    ⦃ z => valid z ∧ value z = value x - value y ⦄ := by
  rcases x with ⟨i | ⟨b,v⟩⟩ <;> rcases y with ⟨j | ⟨c,w⟩⟩
  · exact subtract_small_spec i j
  all_goals simp only [arithmetic.Integer.subtract]; exact sub_general _ _ hx hy rx ry

/-- A concrete two-word input, exercising both loops and cancellation. -/
def big : Integer := ⟨.Big false (.from [0#u64,1#u64] (by simp; scalar_tac))⟩

theorem big_valid : valid big := by simp [valid,big,normalized,mag,low]
theorem big_room : room big := by simp [room,big]; scalar_tac

example : Integer.Insts.CoreCmpOrd.cmp big big ⦃ z => z = Ordering.eq ⦄ := by
  simpa using cmp_spec big big big_valid big_valid

example : arithmetic.Integer.add big big ⦃ z => valid z ∧ value z = 2^65 ⦄ := by
  simpa [big,value,mag,low] using integer_add_spec big big big_valid big_valid big_room big_room

example : arithmetic.Integer.subtract big big ⦃ z => valid z ∧ value z = 0 ⦄ := by
  simpa using integer_subtract_spec big big big_valid big_valid big_room big_room

end Cedar.Verified
