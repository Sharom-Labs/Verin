module

public import Cedar.Verified.Poly.Returned
public import Cedar.Verified.Division

/-! A successful multiword division allocated both normalization buffers.
    Its loop can be replayed with checks disabled: each visited checkpoint
    either continued or would have interrupted the entire computation. -/
public section
open Aeneas Std Result ControlFlow WP cedar_arithmetic magnitude.division
namespace Cedar.Verified.Returned

private theorem shiftRoom (a : View) (s : U64) {out : Words}
    (h : magnitude.shift_left a s = ok out) : a.val.length < Usize.max := by
  by_cases hz : a.val = []
  · simp [hz]; scalar_tac
  simp only [magnitude.shift_left, core.slice.Slice.is_empty] at h
  simp [hz] at h
  obtain ⟨_, _, h⟩ := splitBind h
  obtain ⟨off, _, h⟩ := splitBind h
  obtain ⟨_, _, h⟩ := splitBind h
  obtain ⟨_, _, h⟩ := splitBind h
  obtain ⟨i, hi, h⟩ := splitBind h
  obtain ⟨j, hj, _⟩ := splitBind h
  have e := UScalar.add_equiv a.len off
  rw [hi] at e
  have f := UScalar.add_equiv i 1#usize
  rw [hj] at f
  have := e.2.1
  have := f.2.1
  scalar_tac

set_option maxHeartbeats 800000 in
private theorem replayDigit (run : Run) (s : U64) (d : Words) (l : Usize) (v w : U128)
    (period : Usize) (r q : Words) (i : Usize) {out}
    (h : divide_loop0.body run s d l v w period r q i = ok out)
    (good : ∀ e, out ≠ .done (.Err e)) :
    divide_loop0.body none s d l v w period r q i = ok out := by
  unfold divide_loop0.body at h ⊢
  split at h
  · rename_i pos
    rw [ite_eq_left pos]
    obtain ⟨j, hj, h⟩ := splitBind h
    rw [hj, bind_ok]
    obtain ⟨b, hb, h⟩ := splitBind h
    rw [hb, bind_ok]
    cases b with
    | false => exact h
    | true =>
      simp only [ite_true] at h ⊢
      obtain ⟨check, _, h⟩ := splitBind h
      cases check with
      | Ok u => cases u; simp only [magnitude.checkpoint, bind_ok]; exact h
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        exact (good e h.symm).elim
  · rename_i neg
    rw [ite_eq_right neg]
    exact h

private theorem replayQuotient (run : Run) (s : U64) (d r : Words) (l : Usize) (q : Words)
    (v w : U128) (period i : Usize) {z : Words × Words}
    (h : divide_loop0 run s d r l q v w period i = ok (.Ok z)) :
    divide_loop0 none s d r l q v w period i = ok (.Ok z) := by
  let step := fun (run : Run) (a : Words × Words × Usize) =>
    divide_loop0.body run s d l v w period a.1 a.2.1 a.2.2
  have sim := loopOk (step run) (fun a b => b = .Ok z → loop (step none) a = ok (.Ok z))
  apply sim _ _ _ _ h rfl
  · rintro ⟨x,y,j⟩ _ hd rfl
    rw [loop]
    have eq := replayDigit run s d l v w period x y j hd (by simp)
    simp only [step, eq, bind_ok]
  · rintro ⟨x,y,j⟩ a _ hc ih rfl
    rw [loop]
    have eq := replayDigit run s d l v w period x y j hc (by simp)
    simp only [step, eq, bind_ok]
    exact ih rfl

-- The prefix before the loop is independent of the checkpoint argument.
private theorem replayBind {α β : Type} {x : Result α} {f g : α → Result β} {y : β}
    (h : Aeneas.Std.bind x f = ok y) (next : ∀ a, f a = ok y → g a = ok y) :
    Aeneas.Std.bind x g = ok y := by
  obtain ⟨a, ha, hf⟩ := splitBind h
  rw [ha, bind_ok]
  exact next a hf

set_option maxHeartbeats 900000 in
theorem unsignedOk (a b : View) (na : normalized a.val) (nb : normalized b.val)
    (pos : 0 < mag b.val) (run : Run) {z : Words × Words}
    (h : divide a b run = ok (.Ok z)) : divided (mag a.val) (mag b.val) (.Ok z) := by
  by_cases short : mag a.val < mag b.val ∨ b.val.length = 1
  · exact post (divide_short a b na nb pos short run) h
  unfold divide at h
  obtain ⟨o, ho, h⟩ := splitBind h
  have ord := post (magnitude_compare_spec a b na nb) ho
  have ne : o ≠ .lt := by rw [ord, Ne, compare_lt_iff_lt]; exact fun e => short (.inl e)
  have no : magnitude.is_less o = ok false := by cases o <;> simp_all [magnitude.is_less]
  have many : b.len ≠ 1#usize := by have := fun (e : b.val.length = 1) => short (.inr e); scalar_tac
  simp only [no, bind_ok, Bool.false_eq_true, ite_false, many] at h
  have room : a.val.length < Usize.max ∧ b.val.length < Usize.max := by
    obtain ⟨_, _, h⟩ := splitBind h
    obtain ⟨_, _, h⟩ := splitBind h
    obtain ⟨_, _, h⟩ := splitBind h
    obtain ⟨s, _, h⟩ := splitBind h
    obtain ⟨_, hb, h⟩ := splitBind h
    obtain ⟨_, ha, _⟩ := splitBind h
    exact ⟨shiftRoom a s ha, shiftRoom b s hb⟩
  apply post (divide_all a b na nb pos room.1 room.2 none (by simp [ready, magnitude.checkpoint]))
  unfold divide
  simp only [ho, no, bind_ok, Bool.false_eq_true, ite_false, many]
  repeat' first | exact replayQuotient run _ _ _ _ _ _ _ _ _ h | refine replayBind h ?_; intro _ h

end Cedar.Verified.Returned
