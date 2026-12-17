module
public import Cedar.Verified.Signed
public import Cedar.Verified.Schoolbook
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer
namespace Cedar.Verified

def limbs (x : Integer) : Nat := match x.representation with
  | .Small i => if i.val = 0 then 0 else 1
  | .Big _ v => v.val.length

def correctProduct (x y : Integer) (r : core.result.Result Integer cedar_execution.interrupt.Interrupt) :=
  ∃ z, r = .Ok z ∧ valid z ∧ value z = value x * value y

/-- For a non-interrupted run this branch returns Ok, not just a Rust
    Result that may hide an error. Both signs and either length order. -/
@[step] theorem multiply_schoolbook_spec (x y : Integer) (hx : valid x) (hy : valid y)
    (run : Run) (hr : ready run) (h : usesSchoolbook (limbs x) (limbs y)) :
    arithmetic.Integer.multiply_checked x y run ⦃ correctProduct x y ⦄ := by
  rcases x with ⟨i | ⟨b,v⟩⟩ <;> rcases y with ⟨j | ⟨c,w⟩⟩
  all_goals try (simp [limbs,usesSchoolbook] at h; split_ifs at h <;> omega)
  simp only [limbs] at h
  simp only [arithmetic.Integer.multiply_checked,Integer.magnitude]
  apply spec_bind (clone_spec v)
  intro u hu; subst u
  apply spec_bind (clone_spec w)
  intro u hu; subst u
  apply spec_bind (dispatch v.deref w.deref run hr (by simpa [alloc.vec.Vec.deref] using h))
  rintro _ ⟨p,rfl,_,ep⟩
  simp [core.result.Result.Insts.CoreOpsTry.branch,Integer.is_negative]
  apply spec_bind (pack_all _ p)
  rintro z ⟨hz,e⟩
  simp [alloc.vec.Vec.deref] at ep
  simp only [spec_ok]
  exact ⟨z,rfl,hz,by rw [e]; cases b <;> cases c <;> simp [value,ep]⟩

@[step] theorem multiply_spec (x y : Integer) (hx : valid x) (hy : valid y)
    (run : cedar_execution.run.Run) (hr : ready (some run))
    (h : usesSchoolbook (limbs x) (limbs y)) :
    arithmetic.Integer.multiply x y run ⦃ correctProduct x y ⦄ := by
  unfold arithmetic.Integer.multiply
  exact multiply_schoolbook_spec x y hx hy _ hr h

/-- Remaining target, not a theorem: remove the schoolbook dispatch
    restriction. This includes the one-limb, unbalanced and Karatsuba paths. -/
def FullMultiplication : Prop :=
  ∀ (x y : Integer) (run : Run), valid x → valid y → ready run →
    limbs x + limbs y < Usize.max →
    arithmetic.Integer.multiply_checked x y run ⦃ correctProduct x y ⦄

theorem square_path : usesSchoolbook (limbs big) (limbs big) := by
  simp [usesSchoolbook,limbs,big]; scalar_tac

example : arithmetic.Integer.multiply_checked big big none ⦃ correctProduct big big ⦄ :=
  multiply_schoolbook_spec _ _ big_valid big_valid none (by rfl) square_path

example (run : cedar_execution.run.Run) (hr : ready (some run)) :
    arithmetic.Integer.multiply big big run ⦃ correctProduct big big ⦄ :=
  multiply_spec _ _ big_valid big_valid run hr square_path

end Cedar.Verified
