module
import all Aeneas.Data.List.List
public import Cedar.Verified.Exp.Shift
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Exp
open Enclosure

open limbs.Magnitude

theorem tail (a : View) (n : Usize) : limbs.zero_tail a n
    ⦃ b => b = true → mag a.val = low a.val n.val ⦄ := by
  have := a.property
  suffices limbs.zero_tail_loop a n ⦃ i => a.val.length ≤ i.val → mag a.val = low a.val n.val ⦄ by
    unfold limbs.zero_tail; apply spec_bind this; intro i hi; simp; intro; apply hi; scalar_tac
  unfold limbs.zero_tail_loop
  apply loop.spec_decr_nat (fun i => a.val.length-i.val) (fun i => low a.val i.val = low a.val n.val)
  · intro i e; simp only [limbs.zero_tail_loop.body]; split
    · have lt : i.val < a.val.length := by scalar_tac
      step as ⟨x,hx⟩; split
      · rename_i z; step as ⟨j,hj⟩; rw [hj,low_succ _ _ lt,← hx,z]; simp [e]; omega
      · simp; omega
    · simp; intro le; rw [← e,low_extra _ _ le]
  · rfl

theorem dropped {a : View} {n : Usize} {s : U32} {x y : U64}
    (lt : n.val < a.val.length) (hx : x = a.val[n.val]) (hy : y.val = x.val >>> s.val)
    (z : y = 0#u64) (e : mag a.val = low a.val (n.val+1)) : mag a.val = cut a.val n.val s.val := by
  rw [Nat.shiftRight_eq_div_pow,hx,z] at hy
  have l := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp hy.symm
  rw [e,low_succ _ _ lt]; simp [cut,weight,digitAt,lt,Nat.mod_eq_of_lt l]

theorem shift (a : M) (b : View) (s : U64) (size : count a + s.val/64 + 1 < Usize.max) :
    shift_product a b s ⦃ p => p.1 = .Ok () → count p.2 = count a ∧ number p.2 = mag b.val / 2^s.val ⦄ := by
  unfold shift_product count digits at *
  step as ⟨d,hd⟩; apply spec_bind (UScalar.cast_inBounds_spec .Usize d (by scalar_tac)); intro k hk
  step as ⟨m,hm⟩; step as ⟨r,hr⟩
  have rv : r.val = s.val%64 := by scalar_tac
  apply spec_bind (shift_loop a.limbs b a.limbs.len k r (by omega) (by scalar_tac) rfl); rintro v ⟨lv,ev⟩
  step as ⟨i,hi⟩
  have done (e : mag b.val = cut b.val i.val r.val) : mag v.val = mag b.val / 2^s.val := by
    rw [hi,← ev] at e
    have pow : 2^s.val = 2^r.val * weight k.val := by unfold weight; rw [← pow_add]; congr 1; omega
    rw [e,pow,Nat.mul_comm (mag v.val),Nat.mul_add_div (by unfold weight; positivity),Nat.div_eq_of_lt (cut_bound _ _ _),add_zero]
  simp only [bne_iff_ne,ne_eq]
  split
  · rename_i nz; split
    · have lt : i.val < b.val.length := by scalar_tac
      step as ⟨x,hx⟩; step as ⟨y,hy⟩; split
      · simp [limbs.overflow]
      rename_i z; step as ⟨j,hj⟩
      apply spec_bind (tail b j); intro u hu; cases u
      · simp [limbs.overflow]
      exact (spec_ok _).mpr (fun _ => ⟨lv,done (dropped lt hx hy (not_not.mp z) (by rw [← hj]; exact hu rfl))⟩)
    · have out : b.val.length ≤ i.val := by scalar_tac
      step as ⟨j,hj⟩; apply spec_bind (tail b j); intro u _; cases u
      · simp [limbs.overflow]
      exact (spec_ok _).mpr (fun _ => ⟨lv,done (by simp [cut,digitAt,List.getElem?_eq_none out,low_extra _ _ out])⟩)
  · rename_i z; rw [bind_ok]
    apply spec_bind (tail b i); intro u hu; cases u
    · simp [limbs.overflow]
    exact (spec_ok _).mpr (fun _ => ⟨lv,done (by simpa [cut,not_not.mp z,Nat.mod_one] using hu rfl)⟩)

theorem multiply_shift_spec (a b : M) (s : U64) (scratch : Words) (len : count a = count b)
    (cap : 2*count a + s.val/64 + 1 < Usize.max) : multiply_shift a b s scratch
    ⦃ p => p.1 = .Ok () → count p.2.1 = count a ∧ number p.2.1 = number a * number b / 2^s.val ⦄ := by
  unfold multiply_shift; dsimp only
  apply spec_bind (alloc.vec.Vec.resize_spec _ _ _ _ rfl); intro x hx
  have z : x.val = [] := by simp [hx,List.resize]
  unfold count digits at cap
  step as ⟨i,hi⟩
  apply spec_bind (alloc.vec.Vec.resize_spec _ _ _ _ rfl); intro y hy
  apply spec_bind (rows_spec a b len y (by simp [hy,List.resize,z,hi,count,digits]))
  rintro w ⟨_,e⟩
  apply spec_bind (shift a w.deref s (by unfold count digits; omega)); rintro ⟨r,u⟩ h
  simpa [alloc.vec.Vec.deref,e] using h
end Cedar.Verified.Exp
