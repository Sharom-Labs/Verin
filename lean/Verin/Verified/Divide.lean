module
public import Verin.Verified.Adjust
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer
namespace Verin.Verified

theorem zero_test (x : Integer) (hx : valid x) (nz : value x ≠ 0) : Integer.is_zero x = ok false := by
  rcases x with ⟨i | ⟨b,v⟩⟩
  · simp [value] at nz; simp [is_zero_small,nz]
  · rfl

/-- Interface between the unsigned algorithm and signed floor correction. -/
def UnsignedDivision (a b : Integer) (run : verin_execution.run.Run) :=
  ∀ v w : Words, normalized v.val → normalized w.val → mag v.val = (value a).natAbs →
    mag w.val = (value b).natAbs → v.val.length ≤ limbs a → w.val.length ≤ limbs b →
    magnitude.division.divide v.deref w.deref (some run)
      ⦃ divided (mag v.val) (mag w.val) ⦄

theorem signed_division (a b : Integer) (ha : valid a) (hb : valid b) (nz : value b ≠ 0)
    (sa : limbs a < Usize.max) (sb : limbs b < Usize.max) (run : verin_execution.run.Run)
    (unsigned : UnsignedDivision a b run) :
    arithmetic.Integer.divide_floor a b run ⦃ quotient (value a) (value b) ⦄ := by
  have ax := words_size a ha sa
  have bx := words_size b hb sb
  have asg := negative a ha
  have bsg := negative b hb
  have test := zero_test b hb nz
  rcases a with ⟨x | ⟨an,av⟩⟩ <;> rcases b with ⟨y | ⟨bn,bv⟩⟩
  · exact divide_small_spec x y nz run
  all_goals
    simp [arithmetic.Integer.divide_floor,test]
    apply spec_bind asg
    intro s hs
    apply spec_bind bsg
    intro t ht
    apply spec_bind bx
    rintro ⟨_,_⟩ ⟨w,rfl,nw,lw,ew⟩
    apply spec_bind ax
    rintro ⟨_,_⟩ ⟨v,rfl,nv,lv,ev⟩
    apply spec_bind (unsigned v w nv nw ev ew lv lw)
    rintro _ ⟨q,r,rfl,nq,nr,lt,e⟩
    rw [← ev] at hs
    rw [← ew] at ht
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    split
    · subst t
      apply spec_bind (pack false q nq)
      rintro u ⟨nu,eu⟩
      apply spec_bind (pack s r nr)
      rintro z ⟨nz',ez⟩
      simp only [spec_ok]
      refine ⟨u,z,rfl,nu,nz',?_⟩
      rw [← hs,← ht,eu,ez]
      exact floor_same _ _ _ _ _ e lt
    · rename_i ne
      simp [alloc.vec.Vec.is_empty]
      split
      · rename_i empty
        apply spec_bind (pack true q nq)
        rintro u ⟨nu,eu⟩
        have zero : mag r.val = 0 := by simp [mag,empty,low]
        rw [zero,Nat.add_zero] at e
        rw [zero] at lt
        simp [Integer.ZERO,Integer.small,quotient]
        refine ⟨nu,trivial,?_⟩
        rw [← hs,← ht,eu]
        exact floor_exact _ _ ne _ _ _ e lt
      · rename_i nonempty
        have len : 0 < r.val.length := by simpa [List.length_pos_iff] using nonempty
        have pos : 0 < mag r.val := Nat.lt_of_lt_of_le (by unfold weight; exact Nat.two_pow_pos _)
          (show weight _ ≤ mag r.val from mag_lower nr len)
        have qle := Nat.le_mul_of_pos_right (mag q.val) (show 0 < mag w.val by omega)
        have qlen := length_bound nq (show mag q.val < weight v.val.length by have := mag_bound v.val; omega)
        apply spec_bind (increment q (by omega))
        intro m em
        apply spec_bind (diff_pair w r nr lt.le (by omega))
        rintro d ⟨nd,ed,_⟩
        apply spec_bind (pack_all true m)
        rintro u ⟨nu,eu⟩
        apply spec_bind (pack t d nd)
        rintro z ⟨nz',ez⟩
        simp only [spec_ok]
        refine ⟨u,z,rfl,nu,nz',?_⟩
        rw [← hs,← ht,eu,ez,em]
        exact floor_adjust _ _ ne _ _ _ _ _ e lt pos ed

/-- All signs and arbitrary dividend sizes for a one-word divisor; also
    covers a smaller absolute dividend with a multi-word divisor. -/
@[step] theorem divide_floor_short_spec (a b : Integer) (ha : valid a) (hb : valid b) (nz : value b ≠ 0)
    (sa : limbs a < Usize.max) (sb : limbs b < Usize.max) (run : verin_execution.run.Run)
    (short : (value a).natAbs < (value b).natAbs ∨ (value b).natAbs < 2^64) :
    arithmetic.Integer.divide_floor a b run ⦃ quotient (value a) (value b) ⦄ := by
  apply signed_division a b ha hb nz sa sb run
  intro v w hv hw ev ew _ _
  have pos : 0 < mag w.val := by omega
  have h : mag v.val < mag w.val ∨ w.val.length = 1 := by
    rcases short with lt|word
    · left; omega
    right
    have bound := length_bound hw (show mag w.val < weight 1 by rw [ew]; exact word)
    by_contra! he
    simp [mag,show w.val.length = 0 by omega,low] at pos
  simpa [alloc.vec.Vec.deref] using divide_short v.deref w.deref
    (by simpa [alloc.vec.Vec.deref] using hv) (by simpa [alloc.vec.Vec.deref] using hw)
    (by simpa [alloc.vec.Vec.deref] using pos) (by simpa [alloc.vec.Vec.deref] using h) (some run)

example (run : verin_execution.run.Run) :
    arithmetic.Integer.divide_floor big ⟨.Small (-3)#i64⟩ run ⦃ quotient (value big) (-3) ⦄ :=
  divide_floor_short_spec big ⟨.Small (-3)#i64⟩ big_valid trivial (by simp [value])
    (by simp [limbs,big]; scalar_tac) (by simp [limbs]; scalar_tac) run (Or.inr (by simp [value]))

end Verin.Verified
