module
public import Verin.Verified.Schoolbook
public import Verin.Verified.Addition
@[expose] public section
open Aeneas Std Result WP verin_arithmetic magnitude.multiplication
namespace Verin.Verified

def weight (n : Nat) := 2^(64*n)

theorem weight_add (m n : Nat) : weight (m+n) = weight m * weight n := by
  simp [weight,Nat.mul_add,pow_add]

theorem weight_mono {m n : Nat} (h : m ≤ n) : weight m ≤ weight n :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem mag_bound (xs : List U64) : mag xs < weight xs.length := low_bound _ _ le_rfl

theorem length_bound {xs : List U64} (hn : normalized xs) {n : Nat}
    (h : mag xs < weight n) : xs.length ≤ n := by
  by_contra! he
  exact Nat.not_lt_of_le (Nat.le_trans (weight_mono (show n ≤ xs.length-1 by omega))
    (mag_lower hn (by omega))) h

theorem product_bound (a b : List U64) : mag a * mag b < weight (a.length+b.length) := by
  rw [weight_add]; exact Nat.mul_lt_mul_of_lt_of_lt (mag_bound a) (mag_bound b)

theorem copy_loop (a : View) (s t : Usize) (le : s.val ≤ t.val) (fit : t.val ≤ a.val.length)
    (v : Words) (hv : v.val = []) : magnitude.copy_range_loop a t v s ⦃ w =>
     w.val.length = t.val - s.val ∧ low a.val s.val + mag w.val * weight s.val = low a.val t.val ⦄ := by
  unfold magnitude.copy_range_loop
  apply loop.spec_decr_nat (fun (_,i) => t.val - i.val) (fun (w,i) =>
    s.val ≤ i.val ∧ i.val ≤ t.val ∧ w.val.length = i.val - s.val ∧
    low a.val s.val + mag w.val * weight s.val = low a.val i.val)
  · rintro ⟨w,i⟩ ⟨si,it,len,e⟩
    simp only [magnitude.copy_range_loop.body]
    split
    · have lt : i.val < t.val := by scalar_tac
      step as ⟨x,hx⟩
      step as ⟨u,hu⟩
      step as ⟨j,hj⟩
      refine ⟨by omega,by omega,by simp [hu]; omega,?_,by omega⟩
      rw [hu,mag_push,hj,low_succ _ _ (by omega),← hx,Nat.add_mul,← Nat.add_assoc,e,Nat.mul_assoc]
      change _ + x.val * (weight w.val.length * weight s.val) = _
      rw [← weight_add,show w.val.length + s.val = i.val by omega]; rfl
    · have eq : i.val = t.val := by scalar_tac
      simp only [spec_ok]; exact ⟨by omega,by rwa [eq] at e⟩
  · simp [hv,le,mag,low]

theorem copy_spec (a : View) (s t : Usize) (le : s.val ≤ t.val) (fit : t.val ≤ a.val.length) :
    magnitude.copy_range a s t ⦃ w => normalized w.val ∧ w.val.length ≤ t.val - s.val ∧
      low a.val s.val + mag w.val * weight s.val = low a.val t.val ⦄ := by
  unfold magnitude.copy_range
  step
  apply spec_bind (copy_loop a s t le fit _ (by simp [alloc.vec.Vec.with_capacity]))
  rintro v ⟨len,e⟩
  apply spec_mono (trim_all v)
  rintro w ⟨hn,hw⟩
  exact ⟨hn,length_bound hn (by rw [hw,← len]; exact mag_bound _),by rw [hw,e]⟩

end Verin.Verified
