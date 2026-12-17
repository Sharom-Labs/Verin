module
import Cedar.Verified.Euclid

open Aeneas Std Result WP cedar_arithmetic integer magnitude.multiplication
namespace Cedar.Verified

private def sample (n : Nat) (h : n ≤ Usize.max) : Words :=
  .from (List.replicate n 1#u64) (by simpa using h)

private def shortWords := sample 32 (by scalar_tac)
private def longWords := sample 64 (by scalar_tac)

private theorem smaller_none (n : Nat) (h : n ≤ Usize.max) : Smaller none n := by
  intro a b lt; exact multiply_words a b none rfl (by omega)

example : karatsuba shortWords.deref shortWords.deref none
    ⦃ product shortWords.deref shortWords.deref ⦄ := by
  apply karatsuba_spec _ _ none rfl
  all_goals simp [shortWords,sample,alloc.vec.Vec.deref]
  · scalar_tac
  · exact smaller_none _ (by scalar_tac)

example : unbalanced longWords.deref shortWords.deref none
    ⦃ product longWords.deref shortWords.deref ⦄ := by
  apply unbalanced_spec _ _ none rfl
  all_goals simp [longWords,shortWords,sample,alloc.vec.Vec.deref]
  · scalar_tac
  · exact smaller_none _ (by scalar_tac)

example : multiply_add_limb shortWords 5#u64 3#u64
    ⦃ w => normalized w.val ∧ mag w.val = mag shortWords.val * 5 + 3 ⦄ :=
  single_spec shortWords 5#u64 3#u64 (by simp [shortWords,sample]; scalar_tac)

example : magnitude.copy_range shortWords.deref 0#usize 1#usize ⦃ w =>
    normalized w.val ∧ w.val.length ≤ 1 ∧ low shortWords.deref.val 0 + mag w.val * weight 0 =
      low shortWords.deref.val 1 ⦄ :=
  copy_spec shortWords.deref 0#usize 1#usize (by scalar_tac)
    (by simp [shortWords,sample,alloc.vec.Vec.deref])

example : magnitude.division.divide_by_limb shortWords.deref 7#u64 ⦃ p =>
    normalized p.1.val ∧ p.2.val < 7 ∧ mag p.1.val * 7 + p.2.val = mag shortWords.deref.val ⦄ :=
  word_spec shortWords.deref 7#u64 (by scalar_tac)

example : arithmetic.Integer.multiply_checked threeWords ⟨.Small 0#i64⟩ none
    ⦃ correctProduct threeWords ⟨.Small 0#i64⟩ ⦄ :=
  fullMultiplication threeWords ⟨.Small 0#i64⟩ none (by simp [threeWords,valid,normalized,mag,low])
    trivial rfl (by simp [threeWords,limbs]; scalar_tac)

end Cedar.Verified
