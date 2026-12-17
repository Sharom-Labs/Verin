module
public import Cedar.Verified.Integer

@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer
namespace Cedar.Verified

theorem low_bound (xs : List U64) (n : Nat) (h : n ≤ xs.length) :
    low xs n < 2^(64*n) := by
  induction n with
  | zero => simp [low]
  | succ n ih =>
    rw [low_succ xs n h, Nat.mul_succ, pow_add]
    have b : xs[n].val + 1 ≤ 2^64 := by scalar_tac
    have e := Nat.mul_le_mul_left (2^(64*n)) b
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm _ xs[n].val] at e
    specialize ih (by omega)
    omega

theorem shorter {xs ys : List U64} (h : xs.length < ys.length) (hn : normalized ys) :
    mag xs < mag ys := by
  apply Nat.lt_of_lt_of_le (low_bound xs _ (Nat.le_refl _))
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) (mag_lower hn (by omega))

theorem digit_lt {xs ys : List U64} {i : Nat} (hx : i < xs.length) (hy : i < ys.length)
    (h : xs[i].val < ys[i].val) : low xs (i+1) < low ys (i+1) := by
  rw [low_succ xs i hx, low_succ ys i hy]
  have b := low_bound xs i (by omega)
  have e := Nat.mul_le_mul_right (2^(64*i)) (show xs[i].val + 1 ≤ ys[i].val from h)
  rw [Nat.add_mul, Nat.one_mul] at e
  omega

theorem compare_transfer {α β : Type} [LinearOrder α] [LinearOrder β]
    {a b : α} {c d : β} (lt : a < b ↔ c < d) (gt : b < a ↔ d < c) :
    compare a b = compare c d := by
  cases e : compare c d with
  | lt => exact compare_lt_iff_lt.mpr (lt.mpr (compare_lt_iff_lt.mp e))
  | gt => exact compare_gt_iff_gt.mpr (gt.mpr (compare_gt_iff_gt.mp e))
  | eq =>
    have h := _root_.compare_eq_iff_eq.mp e
    apply _root_.compare_eq_iff_eq.mpr
    exact _root_.le_antisymm (le_of_not_gt (by simp [gt,h])) (le_of_not_gt (by simp [lt,h]))

/-- The high words already scanned agree, so only the low prefix matters. -/
theorem compare_loop_spec (a b : Aeneas.Std.Slice U64) (same : a.val.length = b.val.length) :
    magnitude.compare_loop a b a.len ⦃ z => z = compare (mag a.val) (mag b.val) ⦄ := by
  unfold magnitude.compare_loop
  apply loop.spec_decr_nat (fun i => i.val) (fun i => i.val ≤ a.val.length ∧
    compare (low a.val i.val) (low b.val i.val) = compare (mag a.val) (mag b.val))
  · rintro i ⟨hi, e⟩
    simp only [magnitude.compare_loop.body]
    split
    · step as ⟨j,hj⟩
      step as ⟨x,hx⟩
      step as ⟨y,hy⟩
      have eq : i.val = j.val + 1 := by omega
      rw [eq] at e
      subst x y
      simp only [bne_iff_ne, UScalar.lt_equiv]
      split
      · rename_i ne
        split
        · simp only [spec_ok]
          rw [← e, compare_lt_iff_lt.mpr (digit_lt (by omega) (by omega) (by assumption))]
        · simp only [spec_ok]
          rw [← e, compare_gt_iff_gt.mpr (digit_lt (by omega) (by omega) (by
            rename_i h
            exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt h) (fun e => ne (UScalar.eq_of_val_eq e.symm))))]
      · rename_i he
        rw [low_succ _ _ (by omega), low_succ b.val _ (by omega), not_not.mp he] at e
        simp only [spec_ok]
        refine ⟨by omega, ?_, by omega⟩
        rw [← e]
        exact compare_transfer (by omega) (by omega)
    · have eq : i.val = 0 := by scalar_tac
      simp [← e, eq, low]
  · simp [mag, same]

@[step] theorem magnitude_compare_spec (a b : Aeneas.Std.Slice U64)
    (ha : normalized a.val) (hb : normalized b.val) :
    magnitude.compare a b ⦃ z => z = compare (mag a.val) (mag b.val) ⦄ := by
  simp only [magnitude.compare, bne_iff_ne, UScalar.lt_equiv]
  split
  · split
    · simp only [spec_ok]; exact (compare_lt_iff_lt.mpr (shorter (by scalar_tac) hb)).symm
    · simp only [spec_ok]; exact (compare_gt_iff_gt.mpr (shorter (by scalar_tac) ha)).symm
  · exact compare_loop_spec a b (by scalar_tac)

@[step] theorem cmp_spec (x y : Integer) (hx : valid x) (hy : valid y) :
    Integer.Insts.CoreCmpOrd.cmp x y ⦃ z => z = compare (value x) (value y) ⦄ := by
  rcases x with ⟨i | ⟨b,v⟩⟩ <;> rcases y with ⟨j | ⟨c,w⟩⟩
  · simp only [Integer.Insts.CoreCmpOrd.cmp, spec_ok]; rfl
  · cases c <;> simp [valid, value, Integer.Insts.CoreCmpOrd.cmp] at hy ⊢ <;>
      symm <;> first | apply compare_lt_iff_lt.mpr; scalar_tac | apply compare_gt_iff_gt.mpr; scalar_tac
  · cases b <;> simp [valid, value, Integer.Insts.CoreCmpOrd.cmp] at hx ⊢ <;>
      symm <;> first | apply compare_lt_iff_lt.mpr; scalar_tac | apply compare_gt_iff_gt.mpr; scalar_tac
  · by_cases eq : b = c
    · subst c
      simp only [Integer.Insts.CoreCmpOrd.cmp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      apply spec_bind (magnitude_compare_spec v.deref w.deref (by simpa [alloc.vec.Vec.deref] using hx.1) (by simpa [alloc.vec.Vec.deref] using hy.1))
      intro z hz
      simp [alloc.vec.Vec.deref] at hz
      cases b
      · simp [value, hz]; exact compare_transfer (by omega) (by omega)
      · cases z <;> simp [value] <;> symm
        · apply compare_gt_iff_gt.mpr; have := compare_lt_iff_lt.mp hz.symm; omega
        · apply _root_.compare_eq_iff_eq.mpr; have := _root_.compare_eq_iff_eq.mp hz.symm; omega
        · apply compare_lt_iff_lt.mpr; have := compare_gt_iff_gt.mp hz.symm; omega
    · cases b <;> cases c <;> simp [valid, value, Integer.Insts.CoreCmpOrd.cmp] at hx hy eq ⊢
      · exact (compare_gt_iff_gt.mpr (by omega)).symm
      · exact (compare_lt_iff_lt.mpr (by omega)).symm

example : Integer.Insts.CoreCmpOrd.cmp ⟨.Small (-2)#i64⟩ ⟨.Small 3#i64⟩
    ⦃ z => z = Ordering.lt ⦄ := cmp_spec _ _ trivial trivial

end Cedar.Verified
