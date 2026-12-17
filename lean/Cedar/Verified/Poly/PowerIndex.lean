module
public import Cedar.Verified.Poly.Horner
@[expose] public section
open Aeneas Std Result WP Polynomial cedar_arithmetic integer rational
namespace Cedar.Verified.Poly

theorem zIndex (i : U64) : Integer.from_u64 i ⦃ z => ZB 1 z ∧ value z = i.val ⦄ := by
  simp [Integer.from_u64,lift,Integer.small]
  split
  · rename_i h; change i.val ≤ 9223372036854775807 at h
    simp [ZB,valid,limbs,value,Int.bmod_eq_of_le (n := (i.val : Int)) (m := 18446744073709551616) (by omega) (by omega)]
    split <;> omega
  · rename_i h; change ¬i.val ≤ 9223372036854775807 at h
    have aux (v : Vec U64) (e : v.val = [i]) : ZB 1 ⟨.Big false v⟩ ∧ value ⟨.Big false v⟩ = i.val := by
      simp [ZB,valid,limbs,value,e,normalized,mag,low]; omega
    simp only [spec_ok]; apply aux; rfl

theorem qIndex (i : U64) : (do let z ← Integer.from_u64 i; Rational.from_integer z)
    ⦃ q => QB 1 q ∧ ratValue q = i.val ⦄ := by
  apply spec_bind (zIndex i); rintro z ⟨hz,e⟩
  simp [Rational.from_integer,Integer.ONE,Integer.small]
  have h := from_integer_normal z hz.1
  exact ⟨⟨h.1,max_le hz.2 (show limbs z1 ≤ 1 by decide)⟩,by rw [h.2,e]; simp⟩

end Cedar.Verified.Poly
