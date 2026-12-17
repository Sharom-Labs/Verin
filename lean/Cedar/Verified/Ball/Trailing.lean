module
public import Cedar.Verified.Ball.Length
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

theorem tail_words (xs : List U64) (i : Nat) (hi : i ≤ xs.length) :
    ∃ t, mag xs = low xs i + weight i*t := by
  suffices ∀ j ≥ i, ∃ t, low xs j = low xs i + weight i*t from this _ hi
  intro j lj
  induction j,lj using Nat.le_induction with
  | base => exact ⟨0,by simp⟩
  | succ j lj ih =>
    obtain ⟨t,e⟩ := ih
    refine ⟨t + digitAt xs j * weight (j-i),?_⟩
    rw [low,e,Nat.left_distrib,← Nat.add_assoc,Nat.mul_left_comm (weight i) (digitAt xs j),
      ← weight_add,Nat.add_sub_of_le lj]; rfl

theorem digit_split (xs : List U64) (i : Nat) (hi : i < xs.length) :
    ∃ t, mag xs = low xs i + weight i*(xs[i].val + 2^64*t) := by
  obtain ⟨t,e⟩ := tail_words xs (i+1) hi
  refine ⟨t,?_⟩; rw [e,low_succ _ _ hi,weight_add,show weight 1 = 2^64 by rfl]
  unfold weight; ring

theorem trailing_words (a : View) (size : 64*a.val.length < 2^64) (nz : mag a.val ≠ 0) :
    magnitude.bits.trailing_zeros a ⦃ k => twos (mag a.val) k.val ⦄ := by
  unfold magnitude.bits.trailing_zeros magnitude.bits.trailing_zeros_loop
  apply loop.spec_decr_nat (fun i => a.val.length-i.val) (fun i => low a.val i.val = 0)
  · intro i h
    have lt : i.val < a.val.length := by
      by_contra! ge; rw [low_extra _ _ ge] at h; contradiction
    simp only [magnitude.bits.trailing_zeros_loop.body,ite_eq_left (show i < a.len from lt)]
    step as ⟨x,hx⟩
    split
    · step as ⟨j,hj⟩
      have je : j.val = i.val := by rw [hj,usize64]
      step as ⟨m,hm⟩
      apply spec_bind (trailing64 x (by scalar_tac)); rintro k ⟨⟨u,eu,odd⟩,lk⟩
      step as ⟨s,hs⟩; step as ⟨n,hn⟩
      obtain ⟨t,e⟩ := digit_split a.val i.val lt
      rw [h,zero_add,← hx,eu] at e
      have hp : 2^64 = 2^k.val * 2 * 2^(63-k.val) := by
        rw [← pow_succ,← pow_add,show k.val+1+(63-k.val) = 64 by omega]
      refine ⟨u + 2*(2^(63-k.val)*t),?_,by omega⟩
      rw [e,hp,show n.val = 64*i.val + k.val by scalar_tac,pow_add]; unfold weight; ring
    · step as ⟨j,hj⟩
      exact ⟨by rw [hj,low_succ _ _ lt,← hx,h]; simp [show x.val = 0 by scalar_tac],by omega⟩
  · rfl

theorem trailing (x : Integer) (hx : valid x) (cap : workspace (limbs x)) (nz : value x ≠ 0) :
    bits.Integer.trailing_zero_bits x ⦃ k => twos (value x).natAbs k.val ⦄ := by
  unfold bits.Integer.trailing_zero_bits
  apply spec_bind (words_spec x hx (has_room (by have := cap.1; omega)))
  rintro ⟨a,_⟩ ⟨na,_,e⟩; simp only at na e
  have le := length_bound na (e ▸ limbs_bound x : mag a.val < weight (limbs x))
  rw [← e]; exact trailing_words a (by have := cap.2; omega) (by omega)
end Cedar.Verified.Enclosure
