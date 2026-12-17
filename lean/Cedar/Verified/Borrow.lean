module
public import Cedar.Verified.Limbs
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer
namespace Cedar.Verified

abbrev scratch := Aeneas.Std.Array.make 1#usize [0#u64]

theorem abs64 (x : I64) : magnitude.magnitude_of_i64 x ⦃ a => a.val = x.val.natAbs ⦄ := by
  unfold magnitude.magnitude_of_i64
  split
  · simp only [spec_ok]; scalar_tac
  · step; step; scalar_tac

theorem words_spec (x : Integer) (hx : valid x) (hr : room x) :
    Integer.words x scratch ⦃ p => normalized p.1.val ∧ p.1.val.length < Usize.max ∧
      mag p.1.val = (value x).natAbs ⦄ := by
  rcases x with ⟨i | ⟨b,v⟩⟩
  · simp only [Integer.words]; split
    · simp [lift,normalized,mag,low,value]; exact ⟨by scalar_tac,rfl⟩
    · apply spec_bind (abs64 i)
      intro a ha
      step as ⟨w,hw⟩
      simp [hw,scratch,normalized,mag,low,value,ha,lift]; refine ⟨?_,by scalar_tac⟩
      intro e; apply ‹i = _ → False›; exact IScalar.eq_of_val_eq e
  · simp [Integer.words,alloc.vec.Vec.deref]
    exact ⟨hx.1,hr,by cases b <;> simp [value]⟩

theorem move_words (x : Integer) (hx : valid x) (hr : room x) :
    Integer.into_magnitude x ⦃ v => normalized v.val ∧ v.val.length < Usize.max ∧
      mag v.val = (value x).natAbs ⦄ := by
  rcases x with ⟨i | ⟨b,v⟩⟩
  · simpa only [Integer.into_magnitude,Integer.small,bind_ok] using unpack _ hx hr
  · simp only [Integer.into_magnitude,spec_ok]
    exact ⟨hx.1,hr,by cases b <;> simp [value]⟩

end Cedar.Verified
