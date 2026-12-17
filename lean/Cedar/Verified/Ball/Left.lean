module
public import Cedar.Verified.Ball.Round
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

open magnitude

theorem pad (n : Usize) (v : Words) (hv : v.val = []) :
    shift_left_loop0 n v 0#usize ⦃ w => mag w.val = 0 ∧ w.val.length = n.val ⦄ := by
  unfold shift_left_loop0
  apply loop.spec_decr_nat (fun (_,i) => n.val-i.val) (fun (w,i) =>
    i.val ≤ n.val ∧ mag w.val = 0 ∧ w.val.length = i.val)
  · rintro ⟨w,i⟩ ⟨le,e,l⟩
    simp only [shift_left_loop0.body]; split
    · step as ⟨u,hu⟩; step as ⟨j,hj⟩
      exact ⟨by scalar_tac,by simp [hu,mag_push,e],by simp [hu,hj,l],by scalar_tac⟩
    · simp only [spec_ok]; exact ⟨e,by scalar_tac⟩
  · simp [hv,mag,low]

theorem full_top (xs : List U64) (lo : weight (xs.length-1) ≤ mag xs) : normalized xs := by
  intro h z
  have e : mag xs = low xs (xs.length-1) := by
    unfold mag at *
    conv => lhs; arg 2; rw [← Nat.sub_add_cancel h]
    rw [low_succ _ _ (by omega),z]; simp
  have b : low xs (xs.length-1) < weight (xs.length-1) := low_bound _ _ (by omega)
  omega

theorem left_words (a : View) (na : normalized a.val) (s : U64)
    (fit : a.val.length + s.val/64 + 1 ≤ Usize.max) :
    shift_left a s ⦃ w => normalized w.val ∧ mag w.val = mag a.val * 2^s.val ⦄ := by
  unfold shift_left
  simp [core.slice.Slice.is_empty]
  split
  · rename_i h; simp [h,mag,low,normalized]
  rename_i ne
  have pos := List.length_pos_iff.mpr ne
  step as ⟨i,hi⟩; apply spec_bind (UScalar.cast_inBounds_spec .Usize i (by scalar_tac)); intro n ni; step as ⟨j,hj⟩; step as ⟨k,hk⟩
  have ke : k.val = s.val%64 := by scalar_tac
  have cap : n.val + a.val.length < Usize.max := by omega
  step as ⟨l,hl⟩; step as ⟨m,hm⟩
  apply spec_bind (pad n _ (by simp [alloc.vec.Vec.with_capacity]))
  rintro v ⟨hv,lv⟩
  have eq : mag a.val * 2^s.val = mag a.val * 2^k.val * weight n.val := by
    unfold weight; rw [Nat.mul_assoc,← pow_add,show k.val+64*n.val = s.val by omega]
  have lower : weight (n.val+a.val.length-1) ≤ mag a.val * 2^s.val := by
    rw [eq,show n.val+a.val.length-1 = (a.val.length-1)+n.val by omega,weight_add]
    exact Nat.mul_le_mul_right _ ((mag_lower na pos).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
  split
  · apply spec_mono (left_copy a v n.val hv lv cap)
    rintro w ⟨len,e⟩
    have z : k.val = 0 := by scalar_tac
    have ew : mag w.val = mag a.val * 2^s.val := by rw [eq,z,e,pow_zero,mul_one]
    exact ⟨full_top _ (by rw [len,ew]; exact lower),ew⟩
  · apply spec_bind (left_bits a k (by scalar_tac) (by omega) v n.val hv lv cap)
    rintro ⟨w,c⟩ ⟨len,e⟩; simp only at len e
    rw [← eq] at e
    simp; split
    · rename_i z; simp [z] at e
      simp only [spec_ok]; exact ⟨full_top _ (by rw [len,e]; exact lower),e⟩
    · have cp : 0 < c.val := by scalar_tac
      step as ⟨u,hu⟩
      refine ⟨?_,by rw [hu,mag_push,len]; exact e⟩
      rw [hu]; intro h; simp; scalar_tac

theorem left (x : Integer) (hx : valid x) (s : U64)
    (fit : limbs x + s.val/64 + 1 ≤ Usize.max) : bits.Integer.shift_left x s
    ⦃ z => valid z ∧ value z = value x * 2^s.val ⦄ := by
  unfold bits.Integer.shift_left
  rw [integer_clone,zero_eq x hx,negative_eq x hx]; simp only [bind_ok,decide_eq_true_eq]
  split
  · rename_i z; simp [z,hx]
  split
  · rename_i z; simp [z,hx]
  apply spec_bind (words_spec x hx (has_room (by omega)))
  rintro ⟨a,_⟩ ⟨na,_,e⟩; simp only at na e
  have le := length_bound na (e ▸ limbs_bound x : mag a.val < weight (limbs x))
  apply spec_bind (left_words a na s (by omega))
  rintro w ⟨nw,ew⟩
  apply spec_mono (pack _ _ nw); rintro z ⟨hz,ez⟩
  refine ⟨hz,?_⟩; simp [ez,ew,e]; split
  · rw [abs_of_neg (by omega)]; ring
  · rw [abs_of_nonneg (by omega)]
end Cedar.Verified.Enclosure
