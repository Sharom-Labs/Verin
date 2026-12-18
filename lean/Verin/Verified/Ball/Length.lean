module
public import Verin.Verified.Truncation
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer dyadic scaled rounding
namespace Verin.Verified.Enclosure

/-- Binary length, including the empty representation of zero. -/
def Span (n b : Nat) := n < 2^b ∧ 2^b ≤ 2*n+1

theorem Span.le {n b p : Nat} (h : Span n b) (e : n < 2^p) : b ≤ p := by
  by_contra! lt
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show p+1 ≤ b by omega)
  rw [pow_succ] at this; unfold Span at h; omega

theorem Span.lower {n b : Nat} (h : Span n b) (p : n ≠ 0) : 2^b ≤ 2*n := by
  cases b with
  | zero => simp; omega
  | succ b => unfold Span at h; rw [pow_succ] at *; omega

theorem word_len {x k b : Nat} (e : b+k=64) (lo : 2^63 ≤ x*2^k) (hi : x*2^k < 2^64) :
    x < 2^b ∧ 2^b ≤ 2*x := by
  have t : 2^b * 2^k = 2^64 := by rw [← pow_add,e]
  constructor
  · exact (Nat.mul_lt_mul_right (Nat.two_pow_pos k)).mp (by omega)
  · apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos k)
    rw [t,Nat.mul_assoc]; omega

theorem magnitude_length (a : View) (na : normalized a.val) (cap : workspace a.val.length) :
    magnitude.bit_length a ⦃ b => Span (mag a.val) b.val ⦄ := by
  unfold magnitude.bit_length
  by_cases empty : a.val = []
  · simp [core.slice.Slice.is_empty,empty,Span,mag,low]
  simp [core.slice.Slice.is_empty,empty]
  have large : 0 < a.val.length := List.length_pos_iff.mpr empty
  step as ⟨i,hi⟩; step as ⟨x,hx⟩; step as ⟨m,hm⟩
  have me : m.val = a.val.length := by rw [hm,usize64]; rfl
  step as ⟨j,hj⟩
  have size := cap.2
  step as ⟨t,ht⟩
  have ie : i.val = a.val.length-1 := hi
  have xp : 0 < x.val := by
    simp [normalized] at na
    rw [hx]; specialize na large
    exact Nat.pos_of_ne_zero (by simpa only [ie] using na)
  apply spec_bind (leading x xp)
  rintro k ⟨lt,lo,up⟩
  step as ⟨s,hs⟩
  have sk : s.val = k.val := by scalar_tac
  step as ⟨b,hb⟩; step as ⟨n,hn⟩
  obtain ⟨small,big⟩ := word_len (b := b.val) (by omega) lo up
  have ib : i.val < a.val.length := by omega
  have e : mag a.val = low a.val i.val + x.val*weight i.val := by
    unfold mag; rw [show a.val.length = i.val+1 by omega,low_succ _ _ ib,← hx]; rfl
  have le : low a.val i.val < weight i.val := low_bound _ _ ib.le
  have mul := Nat.mul_le_mul_right (weight i.val) small
  have mul' := Nat.mul_le_mul_right (weight i.val) big
  rw [Nat.succ_mul] at mul; rw [Nat.mul_assoc] at mul'
  unfold Span; rw [show n.val = b.val+64*i.val by omega,pow_add]
  unfold weight at *; omega

theorem length (x : Integer) (hx : valid x) (cap : workspace (limbs x)) :
    Integer.bit_length x ⦃ b => Span (value x).natAbs b.val ⦄ := by
  rcases x with ⟨i | ⟨b,v⟩⟩
  · simp only [Integer.bit_length,value]
    apply spec_bind (abs64 i); intro a ea
    by_cases az : a = 0#u64
    · subst a; rw [← ea]; simp [magnitude.leading_zero_bits,Span,lift]; step as ⟨z,hz⟩; rw [show z.val = 0 by scalar_tac]; decide
    apply spec_bind (leading a (by scalar_tac)); rintro k ⟨lt,lo,up⟩
    step as ⟨s,hs⟩; step as ⟨b,hb⟩
    have := word_len (b := b.val) (by scalar_tac) lo up
    unfold Span; omega
  · cases b <;> simpa [Integer.bit_length,value,alloc.vec.Vec.deref] using
      magnitude_length v.deref (by simpa [alloc.vec.Vec.deref] using hx.1) (by simpa [alloc.vec.Vec.deref,limbs] using cap)
end Verin.Verified.Enclosure
