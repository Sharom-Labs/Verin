module

public import Cedar.Verified.Multiply

/-! Run readiness from a successful magnitude product. Every branch of the magnitude
    product that consults the run checks it before any other work, so a
    product that returns `Ok` either never consulted the run or found it
    ready. -/
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic magnitude.multiplication
namespace Cedar.Verified

private theorem bindOk {α β : Type} {x : Result α} {k : α → Result β} {y : β}
    (h : Aeneas.Std.bind x k = ok y) : ∃ a, x = ok a ∧ k a = ok y := by
  cases x <;> simp_all

theorem karatsubaReady (l s : View) (run : Run) {v : Words}
    (h : karatsuba l s run = ok (.Ok v)) : ready run := by
  rw [karatsuba.eq_1] at h
  obtain ⟨c, hc, h⟩ := bindOk h
  cases c with
  | Ok u => cases u; exact hc
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

theorem unbalancedReady (l s : View) (run : Run) (pos : 0 < l.val.length) {v : Words}
    (h : unbalanced l s run = ok (.Ok v)) : ready run := by
  rw [unbalanced.eq_1] at h
  obtain ⟨i, hi, h⟩ := bindOk h
  obtain ⟨w, hw, h⟩ := bindOk h
  obtain ⟨⟨r, w'⟩, hr, h⟩ := bindOk h
  rw [add_pieces_from.eq_1] at hr
  have : ¬ (0#usize ≥ Slice.len l) := by scalar_tac
  simp only [this, ite_false] at hr
  obtain ⟨c, hc, hr⟩ := bindOk hr
  cases c with
  | Ok u => cases u; exact hc
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr
    obtain ⟨rfl, -⟩ := hr
    simp [uncurry, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

theorem schoolbookReady (l s : View) (run : Run) (pos : 0 < s.val.length) {v : Words}
    (h : schoolbook l s run = ok (.Ok v)) : ready run := by
  unfold schoolbook at h
  obtain ⟨i, hi, h⟩ := bindOk h
  obtain ⟨p, hp, h⟩ := bindOk h
  obtain ⟨q, hq, h⟩ := bindOk h
  obtain ⟨w, hw, h⟩ := bindOk h
  unfold schoolbook_loop0 at h
  rw [loop] at h
  simp only [schoolbook_loop0.body] at h
  have lt : 0#usize < Slice.len s := by scalar_tac
  simp only [lt, ite_true, core.num.Usize.is_multiple_of, UScalar.is_multiple_of] at h
  simp at h
  obtain ⟨c, hc, h⟩ := bindOk h
  cases c with
  | Ok u => cases u; exact hc
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

private theorem orderedReady (l s : View) (run : Run) (pos : 0 < s.val.length)
    (lpos : 0 < l.val.length) {v : Words}
    (h : (if s.len = 1#usize then do
        let x ← s.index_usize 0#usize
        let u ← multiply_limb l x
        ok (core.result.Result.Ok u)
      else if s.len < KARATSUBA_THRESHOLD then schoolbook l s run
      else do
        let twice ← 2#usize * s.len
        if twice ≤ l.len then unbalanced l s run else karatsuba l s run) = ok (.Ok v)) :
    ready run ∨ s.len = 1#usize := by
  by_cases one : s.len = 1#usize
  · exact .inr one
  left
  simp only [one, ite_false] at h
  split at h
  · exact schoolbookReady l s run pos h
  · obtain ⟨d, hd, h⟩ := bindOk h
    split at h
    · exact unbalancedReady l s run lpos h
    · exact karatsubaReady l s run h

/-- A successful product either found the run ready or never consulted it. -/
theorem multiplyReady (a b : View) (run : Run) {v : Words}
    (h : multiply a b run = ok (.Ok v)) : ready run ∨ multiply a b run = multiply a b none := by
  by_cases az : a.val.length = 0
  · right; rw [multiply.eq_1, multiply.eq_1]; simp [core.slice.Slice.is_empty, az]
  by_cases bz : b.val.length = 0
  · right; rw [multiply.eq_1, multiply.eq_1]; simp [core.slice.Slice.is_empty, az, bz]
  rw [multiply.eq_1] at h
  simp [core.slice.Slice.is_empty, az, bz] at h
  split at h
  · rename_i ord
    rcases orderedReady a b run (by omega) (by omega) (by simpa using h) with r | one
    · exact .inl r
    · right; rw [multiply.eq_1, multiply.eq_1]
      have c : Slice.len a ≥ Slice.len b := by scalar_tac
      simp only [core.slice.Slice.is_empty, c, ite_true, bind_ok, uncurry]
      simp only [one, ite_true]
  · rename_i ord
    rcases orderedReady b a run (by omega) (by omega) (by simpa using h) with r | one
    · exact .inl r
    · right; rw [multiply.eq_1, multiply.eq_1]
      have c : ¬ Slice.len a ≥ Slice.len b := by scalar_tac
      simp only [core.slice.Slice.is_empty, c, ite_false, bind_ok, uncurry]
      simp only [one, ite_true]

private theorem okOf {α : Type} {x : Result α} {p : α → Prop} (s : x ⦃ p ⦄) {y : α}
    (h : x = ok y) : p y := by
  rw [h] at s
  simpa [WP.spec_ok] using s

/-- The integer product is correct whenever it returns `Ok`, for any run:
readiness of the run is no longer assumed, only the limb-count bound. -/
theorem integerProductOk (x y : integer.Integer) (hx : valid x) (hy : valid y)
    (run : cedar_execution.run.Run) (size : limbs x + limbs y < Usize.max) {z : integer.Integer}
    (h : integer.arithmetic.Integer.multiply x y run = ok (.Ok z)) :
    valid z ∧ value z = value x * value y := by
  by_cases hr : ready (some run)
  · obtain ⟨z', e, r⟩ := okOf (multiply_spec x y hx hy run hr size) h
    cases e
    exact r
  unfold integer.arithmetic.Integer.multiply at h
  have same : integer.arithmetic.Integer.multiply_checked x y (some run) =
      integer.arithmetic.Integer.multiply_checked x y none := by
    rcases x with ⟨i | ⟨b, v⟩⟩ <;> rcases y with ⟨j | ⟨c, w⟩⟩
    · simp only [integer.arithmetic.Integer.multiply_checked]
    all_goals
      simp only [integer.arithmetic.Integer.multiply_checked] at h ⊢
      obtain ⟨⟨p, q⟩, hp, h⟩ := bindOk h
      simp only [uncurry] at h
      obtain ⟨⟨p', q'⟩, hp', h⟩ := bindOk h
      simp only [uncurry] at h
      obtain ⟨r, hm, h⟩ := bindOk h
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok u =>
        rcases multiplyReady p p' (some run) hm with r | meq
        · exact absurd r hr
        · simp only [hp, hp', bind_ok, uncurry, meq]
  rw [same] at h
  obtain ⟨z', e, r⟩ := okOf (fullMultiplication x y none hx hy rfl size) h
  cases e
  exact r

end Cedar.Verified
