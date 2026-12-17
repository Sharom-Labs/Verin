module
import Cedar.Verified.Truncation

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

-- With B = 2^64, D = B^3/2 + 1 and A = B^3, the D3 prefix
-- test accepts 2, although A = 2*D - 2. D6 has to restore one D.
private def dividend : Words := .from [0#u64,0#u64,0#u64,1#u64] (by simp; scalar_tac)
private def divisor : Words := .from [1#u64,0#u64,9223372036854775808#u64] (by simp; scalar_tac)

example : magnitude.division.divide_loop0_loop0 dividend 3#usize 9223372036854775808#u128
    0#u128 0#usize 2#u128 0#u128 ⦃ q => q.val = 2 ⦄ := by
  unfold magnitude.division.divide_loop0_loop0
  rw [loop.eq_1]
  simp [magnitude.division.divide_loop0_loop0.body,base_eq]
  step as ⟨m,hm⟩
  step as ⟨b,hb⟩
  step as ⟨j,hj⟩
  step as ⟨k,hk⟩
  step as ⟨x,hx⟩
  · simp [dividend]; scalar_tac
  step as ⟨y,hy⟩
  step as ⟨z,hz⟩
  simp [show m.val = 0 by scalar_tac]

example : magnitude.division.divide dividend.deref divisor.deref none ⦃ out =>
    ∃ q r, out = .Ok (q,r) ∧ mag q.val = 1 ∧ mag r.val = 2^191-1 ⦄ := by
  apply spec_mono (divide_vec dividend divisor (by simp [dividend,normalized])
    (by simp [divisor,normalized]) (by simp [divisor,mag,low])
    (by simp [dividend]; scalar_tac) (by simp [divisor]; scalar_tac) none rfl)
  rintro _ ⟨q,r,rfl,_,_,lt,e⟩
  simp [dividend,divisor,mag,low] at lt e
  exact ⟨q,r,rfl,by unfold mag; omega,by unfold mag; omega⟩

-- The two endpoint quotients 18/7 and 17/8 agree; the full inputs have
-- nonzero discarded tails, 175 = 17*10+5 and 73 = 7*10+3.
example : gcd.lehmer_step_loop 17#i128 7#i128 1#i128 0#i128 0#i128 1#i128 ⦃ p =>
    Int.gcd (Lehmer.row 175 73 p.1.val p.2.1.val) (Lehmer.row 175 73 p.2.2.1.val p.2.2.2.val) = 1 ⦄ := by
  apply spec_mono (Lehmer.matrix_loop 175 73 10 5 3 17#i128 7#i128 (by constructor <;> omega)
    (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac))
  rintro p ⟨_,_,h⟩; rw [h.gcd]; decide

-- A negative two-word input, retaining bits from both words.
private def crossing : Integer := ⟨.Big true (.from [8#u64,1#u64] (by simp; scalar_tac))⟩

example : bits.Integer.shift_right_small crossing 3#u64
    ⦃ z => valid z ∧ value z = -(2^61+1) ⦄ := by
  apply spec_mono (short_truncation crossing (by simp [crossing,valid,normalized,mag,low])
    (by simp [crossing,room]; scalar_tac) 3#u64 (by simp [crossing,value,mag,low]))
  rintro z ⟨hz,ez⟩
  exact ⟨hz,by rw [ez]; decide⟩

example : Integer.words ⟨.Small core.num.I64.MIN⟩ scratch
    ⦃ p => mag p.1.val = 2^63 ⦄ := by
  apply spec_mono (words_spec ⟨.Small core.num.I64.MIN⟩ trivial trivial)
  rintro p ⟨_,_,e⟩; rw [e]; rfl

end Cedar.Verified
