module
public import Cedar.Verified.Karatsuba
public import Cedar.Verified.Single
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic magnitude.multiplication
namespace Cedar.Verified

theorem ordered (a b : View) (run : Run) (hr : ready run)
    (pos : 0 < b.val.length) (order : b.val.length ≤ a.val.length)
    (fit : a.val.length + b.val.length < Usize.max)
    (ih : Smaller run (a.val.length+b.val.length)) :
    (if b.len = 1#usize then do
       let v ← magnitude.copy_range a 0#usize a.len
       let x ← b.index_usize 0#usize
       let u ← multiply_add_limb v x 0#u64
       ok (core.result.Result.Ok u)
     else if b.len < KARATSUBA_THRESHOLD then schoolbook a b run
     else do
       let twice ← 2#usize * b.len
       if twice ≤ a.len then unbalanced a b run else karatsuba a b run)
       ⦃ product a b ⦄ := by
  split
  · have one : b.val.length = 1 := by scalar_tac
    apply spec_bind (copy_spec a 0#usize a.len (by scalar_tac) (by scalar_tac))
    rintro v ⟨_,lv,ev⟩
    simp [low,weight] at lv ev
    step as ⟨x,hx⟩
    apply spec_bind (single_spec v x 0#u64 (by omega))
    rintro w ⟨hn,e⟩
    simp only [spec_ok]
    exact ⟨w,rfl,hn,by rw [e,ev,mag_one one,hx]; simp [mag]⟩
  · unfold KARATSUBA_THRESHOLD
    split
    · exact schoolbook_spec a b run hr (by omega) (by omega)
    · have large : 32 ≤ b.val.length := by scalar_tac
      step as ⟨d,hd⟩
      split
      · exact unbalanced_spec a b run hr (by scalar_tac) pos fit ih
      · exact karatsuba_spec a b run hr order large (by scalar_tac) fit ih

/-- Strong induction by total limb count. Neither the inputs nor intermediate
    sums need be normalized: the result always is. -/
theorem multiply_words (a b : View) (run : Run) (hr : ready run)
    (fit : a.val.length + b.val.length < Usize.max) : multiply a b run ⦃ product a b ⦄ := by
  have ih : Smaller run (a.val.length+b.val.length) := by
    intro x y lt
    exact multiply_words x y run hr (by omega)
  rw [multiply.eq_1]
  by_cases az : a.val.length = 0
  · simp [core.slice.Slice.is_empty,az,product,normalized,mag,low]
  by_cases bz : b.val.length = 0
  · simp [core.slice.Slice.is_empty,az,bz,product,normalized,mag,low]
  simp [core.slice.Slice.is_empty,az,bz]
  split
  · simpa using ordered a b run hr (by omega) (by scalar_tac) fit ih
  · have swap : product b a = product a b := by
      funext r; simp [product,Nat.mul_comm (mag b.val)]
    rw [Nat.add_comm] at ih
    simpa [swap] using ordered b a run hr (by omega) (by scalar_tac) (by omega) ih
termination_by a.val.length+b.val.length

end Cedar.Verified
