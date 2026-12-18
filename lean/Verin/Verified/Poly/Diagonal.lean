module
import all Aeneas.Std.Scalar.Core
public import Verin.Verified.Poly.ModSum
@[expose] public section
open Aeneas Std Result WP Polynomial
namespace Verin.Verified.Poly

variable {α R : Type} [CommRing R] (f : α → R) (a b : List α)

noncomputable def diagonal (k i : Nat) := (part f a i * dense f b).coeff k

theorem diagonal_start (k : Nat) : diagonal f a b k (k+1-b.length) = 0 := by
  rw [diagonal,coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have e : x.1+x.2 = k := Finset.mem_antidiagonal.mp hx
  rw [part_coeff]; split
  · rw [outside _ _ _ (by omega),mul_zero]
  · rw [zero_mul]

theorem diagonal_end (k i : Nat) (hi : min (k+1) a.length ≤ i) :
    diagonal f a b k i = (dense f a * dense f b).coeff k := by
  rw [diagonal,coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have e : x.1+x.2 = k := Finset.mem_antidiagonal.mp hx
  rw [part_coeff]; split
  · rw [dense_coeff f a]
  · rw [outside f a _ (by omega)]

theorem diagonal_step (k i : Nat) (left : i < a.length) (le : i ≤ k) (right : k-i < b.length) :
    diagonal f a b k (i+1) = diagonal f a b k i + f a[i]*f b[k-i] := by
  unfold diagonal
  rw [part,add_mul,coeff_add,mul_right_comm (C _),coeff_mul_X_pow',ite_eq_left le,coeff_C_mul,inside _ _ _ right]
  simp [atD,left]

theorem productOutside (k : Nat) (h : a.length+b.length-1 ≤ k) : (dense f a*dense f b).coeff k = 0 := by
  rw [coeff_mul]; apply Finset.sum_eq_zero; intro x hx
  have e : x.1+x.2 = k := Finset.mem_antidiagonal.mp hx
  by_cases lt : x.1 < a.length
  · rw [outside f b _ (by omega),mul_zero]
  · rw [outside f a _ (by omega),zero_mul]

theorem widen (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; scalar_tac

theorem accRoom (x y : U64) : x.val*y.val+2^64 ≤ U128.max := by
  have h := Nat.mul_le_mul x.hmax y.hmax
  scalar_tac

theorem accumulate (m s p : U128) (pos : 0 < m.val) (bound : m.val < 2^64) (hp : p.val+2^64 ≤ U128.max) :
    (do let t ← core.num.U128.MAX - p
        let u ← if s > t then s % m else ok s
        u + p) ⦃ z => (z.val : ZMod m.val) = (s.val : ZMod m.val) + p.val ⦄ := by
  have mx : core.num.U128.MAX.val = U128.max := by simp [core.num.U128.MAX,U128.max,U128.rMax,U128.numBits]
  have h : p.val ≤ core.num.U128.MAX.val := by omega
  step as ⟨t,ht⟩
  split
  · step as ⟨u,hu⟩
    have := Nat.mod_lt s.val pos
    step as ⟨z,hz⟩
    rw [hz,hu,Nat.cast_add,ZMod.natCast_mod]
  · simp only [bind_ok]
    step as ⟨z,hz⟩; rw [hz,Nat.cast_add]

end Verin.Verified.Poly
