module
public import Cedar.Verified.Signed
public import Cedar.Verified.Dispatch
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
  simp only [arithmetic.Integer.multiply_checked,Integer.words,bind_ok]
  apply spec_bind (dispatch v.deref w.deref run hr (by simpa [alloc.vec.Vec.deref] using h))
  rintro _ ⟨p,rfl,_,ep⟩
  simp [core.result.Result.Insts.CoreOpsTry.branch,Integer.is_negative]
  apply spec_bind (pack_all _ p)
  rintro z ⟨hz,e⟩
  simp [alloc.vec.Vec.deref] at ep
  simp only [spec_ok]
  exact ⟨z,rfl,hz,by rw [e]; cases b <;> cases c <;> simp [value,ep]⟩

theorem unpack_size (x : Integer) (hx : valid x) (size : limbs x < Usize.max) :
    Integer.magnitude x ⦃ v => normalized v.val ∧ v.val.length ≤ limbs x ∧
      mag v.val = (value x).natAbs ⦄ := by
  have roomX : room x := by
    rcases x with ⟨i | ⟨b,v⟩⟩
    · trivial
    · exact size
  apply spec_mono (unpack x hx roomX)
  rintro v ⟨hn,_,ev⟩
  refine ⟨hn,length_bound hn ?_,ev⟩
  rw [ev]
  rcases x with ⟨i | ⟨b,w⟩⟩
  · simp [value,limbs]; split <;> simp [weight] <;> scalar_tac
  · cases b <;> simpa [value,limbs] using mag_bound w.val

theorem words_size (x : Integer) (hx : valid x) (size : limbs x < Usize.max) :
    Integer.words x scratch ⦃ p => ∃ v : Words, p.1 = v.deref ∧ normalized v.val ∧
      v.val.length ≤ limbs x ∧ mag v.val = (value x).natAbs ⦄ := by
  have roomX : room x := by
    rcases x with ⟨i | ⟨b,v⟩⟩
    · trivial
    · exact size
  apply spec_mono (words_spec x hx roomX)
  rintro ⟨s,_⟩ ⟨hn,_,e⟩
  refine ⟨⟨s⟩,by apply Slice.ext; simp [alloc.vec.Vec.deref]; rfl,hn,length_bound hn ?_,e⟩
  rw [e]
  rcases x with ⟨i | ⟨b,w⟩⟩
  · simp [value,limbs]; split <;> simp [weight] <;> scalar_tac
  · cases b <;> simpa [value,limbs] using mag_bound w.val

theorem signed_mul (s t : Bool) (a b : Nat) :
    signed (s != t) (a*b) = signed s a * signed t b := by
  cases s <;> cases t <;> simp [signed]

/-- All dispatch paths, with space for the result and successful checkpoints. -/
def FullMultiplication : Prop :=
  ∀ (x y : Integer) (run : Run), valid x → valid y → ready run →
    limbs x + limbs y < Usize.max →
    arithmetic.Integer.multiply_checked x y run ⦃ correctProduct x y ⦄

theorem fullMultiplication : FullMultiplication := by
  intro x y run hx hy hr size
  have left := words_size x hx (by omega)
  have right := words_size y hy (by omega)
  have negx := negative x hx
  have negy := negative y hy
  rcases x with ⟨i | ⟨b,v⟩⟩ <;> rcases y with ⟨j | ⟨c,w⟩⟩
  · exact multiply_small_spec i j run
  all_goals
    simp only [arithmetic.Integer.multiply_checked]
    apply spec_bind left
    rintro ⟨_,_⟩ ⟨u,rfl,_,lu,eu⟩
    apply spec_bind right
    rintro ⟨_,_⟩ ⟨t,rfl,_,lt,et⟩
    apply spec_bind (multiply_words u.deref t.deref run hr (by simp [alloc.vec.Vec.deref]; omega))
    rintro _ ⟨p,rfl,hp,ep⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_bind negx
    intro s hs
    apply spec_bind negy
    intro r er
    apply spec_bind (pack (s != r) p hp)
    rintro z ⟨hz,e⟩
    simp [alloc.vec.Vec.deref] at ep
    simp only [spec_ok]
    refine ⟨z,rfl,hz,?_⟩
    change value z = signed (s != r) (mag p.val) at e
    rw [e,ep,eu,et,signed_mul,hs,er]

@[step] theorem multiply_spec (x y : Integer) (hx : valid x) (hy : valid y)
    (run : cedar_execution.run.Run) (hr : ready (some run))
    (size : limbs x + limbs y < Usize.max) :
    arithmetic.Integer.multiply x y run ⦃ correctProduct x y ⦄ := by
  unfold arithmetic.Integer.multiply
  exact fullMultiplication x y _ hx hy hr size

theorem square_path : usesSchoolbook (limbs big) (limbs big) := by
  simp [usesSchoolbook,limbs,big]; scalar_tac

example : arithmetic.Integer.multiply_checked big big none ⦃ correctProduct big big ⦄ :=
  multiply_schoolbook_spec _ _ big_valid big_valid none (by rfl) square_path

theorem square_size : limbs big + limbs big < Usize.max := by
  simp [limbs,big]; scalar_tac

example : arithmetic.Integer.multiply_checked big big none ⦃ correctProduct big big ⦄ :=
  fullMultiplication _ _ none big_valid big_valid (by rfl) square_size

example (run : cedar_execution.run.Run) (hr : ready (some run)) :
    arithmetic.Integer.multiply big big run ⦃ correctProduct big big ⦄ :=
  multiply_spec _ _ big_valid big_valid run hr square_size

end Cedar.Verified
