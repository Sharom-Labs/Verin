module
public import Verin.Extracted.Arithmetic.Model

@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer
namespace Verin.Verified

/-- Value of the low `n` words, least significant first. -/
def low (xs : List U64) : Nat → Nat
  | 0 => 0
  | n + 1 => low xs n + (xs[n]?.getD 0#u64).val * 2^(64*n)

def mag (xs : List U64) := low xs xs.length

def normalized (xs : List U64) : Prop :=
  ∀ h : 0 < xs.length, xs[xs.length-1] ≠ 0#u64

def value (x : Integer) : Int :=
  match x.representation with
  | .Small i => i.val
  | .Big neg v => if neg then -(mag v.val : Int) else mag v.val

/-- Small is intrinsically bounded. Big excludes *both* endpoints of the
    signed range, in particular negative 2^63 must be Small. -/
def valid (x : Integer) : Prop :=
  match x.representation with
  | .Small _ => True
  | .Big neg v => normalized v.val ∧
      (if neg then 2^63 < mag v.val else 2^63 ≤ mag v.val)

theorem small_iff (x : Integer) (hx : valid x) :
    (∃ i, x.representation = .Small i) ↔ -(2^63) ≤ value x ∧ value x < 2^63 := by
  rcases x with ⟨i | ⟨b,v⟩⟩
  · simp [value]; scalar_tac
  · cases b <;> simp [valid,value] at hx ⊢ <;> omega

@[step] theorem from_i64_spec (i : I64) :
    Integer.from_i64 i ⦃ z => valid z ∧ value z = i.val ⦄ := by
  simp [Integer.from_i64, Integer.small, valid, value]

example : Integer.from_i64 7#i64 ⦃ z => valid z ∧ value z = 7 ⦄ := from_i64_spec _

@[step] theorem signum_spec (x : Integer) (hx : valid x) :
    Integer.signum x ⦃ z => z.val = (value x).sign ⦄ := by
  rcases x with ⟨i | ⟨b,v⟩⟩
  · simp only [Integer.signum, value, gt_iff_lt, IScalar.lt_equiv]
    change (if i.val < 0 then ok (-1)#i32 else if 0 < i.val then ok 1#i32 else ok 0#i32) ⦃ z => z.val = i.val.sign ⦄
    split
    · rename_i h; rw [Int.sign_eq_neg_one_of_neg h]; simp
    split
    · rename_i h; rw [Int.sign_eq_one_of_pos h]; simp
    have h : i.val = 0 := by omega
    simp [h]
  · cases b <;> simp [valid, value, Integer.signum] at hx ⊢
    · exact (Int.sign_eq_one_of_pos (by omega)).symm
    · exact (Int.sign_eq_one_of_pos (by omega)).symm

example : Integer.signum ⟨.Small (-3)#i64⟩ ⦃ z => z.val = -1 ⦄ :=
  signum_spec _ trivial

theorem clone_spec (v : alloc.vec.Vec U64) :
    alloc.vec.CloneVec.clone core.clone.CloneU64 v ⦃ z => z = v ⦄ := by
  unfold alloc.vec.CloneVec.clone
  apply spec_bind (Slice.clone_spec (by intros; rfl))
  rintro s rfl
  simp

theorem trim_spec (v : alloc.vec.Vec U64) (hv : normalized v.val) :
    magnitude.trim v ⦃ z => z = v ⦄ := by
  unfold magnitude.trim magnitude.trim_loop
  dsimp only
  rw [loop.eq_1]
  simp only [magnitude.trim_loop.body]
  split
  · rename_i h
    step as ⟨i, hi⟩
    step as ⟨a, ha⟩
    have pos : 0 < v.val.length := by scalar_tac
    have nz : a ≠ 0#u64 := by simpa [ha, hi] using hv pos
    simp [nz]
  · simp


theorem low_succ (xs : List U64) (i : Nat) (h : i < xs.length) :
    low xs (i+1) = low xs i + xs[i].val * 2^(64*i) := by
  simp [low, h]

theorem mag_lower {xs : List U64} (h : normalized xs) (p : 0 < xs.length) :
    2^(64*(xs.length-1)) ≤ mag xs := by
  have nz : 1 ≤ xs[xs.length-1].val := by
    by_contra! he
    exact h p (UScalar.eq_of_val_eq (by change _ = 0; omega))
  have e := low_succ xs (xs.length-1) (by omega)
  rw [Nat.sub_add_cancel p] at e
  unfold mag
  rw [e]
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ nz) (Nat.le_add_left _ _)

theorem mag_one {xs : List U64} (h : xs.length = 1) :
    mag xs = xs[0].val := by
  unfold mag
  rw [h, low_succ xs 0 (by omega)]
  simp [low]

theorem minimum : integer.MINIMUM_SMALL_MAGNITUDE = ok 9223372036854775808#u64 := by
  unfold integer.MINIMUM_SMALL_MAGNITUDE
  rfl

theorem negate_big (b : Bool) (v : alloc.vec.Vec U64) (hx : valid ⟨.Big b v⟩) :
    Integer.negate ⟨.Big b v⟩ ⦃ z => valid z ∧ value z = -value ⟨.Big b v⟩ ⦄ := by
  obtain ⟨hn,hm⟩ := hx
  have pos : 0 < v.val.length := by
    by_contra! h
    simp [mag, Nat.eq_zero_of_le_zero h, low] at hm
  simp only [Integer.negate]
  apply spec_bind (clone_spec v)
  intro w hw; subst w
  unfold Integer.from_sign_magnitude
  apply spec_bind (trim_spec v hn)
  intro w hw; subst w
  simp [alloc.vec.Vec.is_empty, Nat.ne_of_gt pos]
  split
  · rename_i he
    have one : v.val.length = 1 := by scalar_tac
    have e := mag_one one
    step as ⟨a,ha⟩
    have av : a.val = mag v.val := by simp [ha,e]
    cases b <;> simp [minimum,valid,value] at hm ⊢
    · rw [ite_eq_right (by omega)]
      split
      · rename_i eq; rw [eq] at av; simp [Integer.small, I64.rMin, ← av]
      · rename_i h
        have ne : a.val ≠ 9223372036854775808 := fun e => h (UScalar.eq_of_val_eq e)
        simp [hn]; omega
    · step as ⟨j,hj⟩
      have h : j.val = 9223372036854775807 := by rw [hj]; rfl
      rw [ite_eq_right (by omega)]
      simp [hn]; omega
  · rename_i he
    have two : 2 ≤ v.val.length := by scalar_tac
    have h := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 64 ≤ 64*(v.val.length-1) by omega)) (mag_lower hn pos)
    cases b <;> simp [valid, value, hn] <;> omega

@[step] theorem negate_spec (x : Integer) (hx : valid x) :
    Integer.negate x ⦃ z => valid z ∧ value z = -value x ⦄ := by
  rcases x with ⟨i | ⟨b,v⟩⟩
  · simp only [Integer.negate]
    split
    · rename_i h
      subst i
      rw [minimum]
      step
      subst i
      simp [valid, value, normalized, mag, low, alloc.slice.Slice.into_vec, Array.to_slice,
        alloc.vec.Vec.val, I64.rMin]
    · step as ⟨j,hj⟩
      · exact fun h => ‹¬i = core.num.I64.MIN› (IScalar.eq_of_val_eq (by simpa [IScalar.min, I64.min_eq, I64.rMin] using h))
      simp [Integer.small, valid, value, hj]
  · exact negate_big b v hx

example : Integer.negate ⟨.Small core.num.I64.MIN⟩ ⦃ z => valid z ∧ value z = 2^63 ⦄ :=
  negate_spec _ trivial

example (v : alloc.vec.Vec U64) (h : v.val = [9223372036854775808#u64]) :
    Integer.negate ⟨.Big false v⟩ ⦃ z => valid z ∧ value z = -(2^63) ⦄ := by
  have hv : valid ⟨.Big false v⟩ := by simp [valid, h, normalized, mag, low]
  simpa [value, h, mag, low] using negate_spec _ hv

end Verin.Verified
