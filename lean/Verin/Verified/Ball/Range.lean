module
public import Verin.Verified.Ball.Integer
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer dyadic scaled rounding
namespace Verin.Verified.Enclosure

structure Moderate (x : ℝ) : Prop where
  lo : x ≠ 0 → unit (-(limit:ℤ)) ≤ |x|
  hi : |x| < unit limit

theorem of_integer {z : ℤ} (h : z.natAbs < 2^limit) : Moderate z := by
  constructor
  · intro nz; have ne : z ≠ 0 := by exact_mod_cast nz
    have l : unit (-(limit:ℤ)) ≤ unit 0 := unit_mono.mpr (by omega)
    rw [show unit 0 = 1 by simp [unit]] at l
    apply l.trans; exact_mod_cast (show (1:ℤ) ≤ |z| by rw [← Int.natCast_natAbs]; omega)
  · rw [unit_nat]; have t : (z.natAbs:ℝ) < 2^limit := by exact_mod_cast h
    simpa using t

theorem abs_fit_exp {m : D} (nz : value m.mantissa ≠ 0) : unit m.exponent.val ≤ |real m| := by
  rw [real_abs]; apply le_mul_of_one_le_left (unit_pos _).le
  exact_mod_cast (show 1 ≤ (value m.mantissa).natAbs by omega)

theorem exp_range {x : ℝ} {m : D} {o : Ordering} {p : U64} (h : Rounded x p.val .Nearest (m,o))
    (hp : p.val ≤ limit) (ne : o ≠ .eq) (small : Moderate x) :
    -(3*(limit:ℤ)) ≤ m.exponent.val ∧ m.exponent.val ≤ 2*(limit:ℤ) := by
  have bd : Bounded m := h.bounded hp
  have len := length _ bd.mant bd.cap
  cases eq : Integer.bit_length m.mantissa <;> simp [eq] at len
  rename_i b
  have er : 2*|real m-x| ≤ unit (m.exponent.val+b.val-p.val) := (h.error _ len).2
  have pp : 0 < p.val := by
    by_contra! z
    have s : precision m 0 := by have := h.short; rwa [show p.val = 0 by omega] at this
    have e : value m.mantissa = 0 := by unfold precision at s; rw [pow_zero] at s; omega
    have sign := h.sign; simp only [(real_zero _).mpr e] at sign
    have x0 : x = 0 := by grind
    have cmp := h.cmp; cases o <;> simp [Relative,x0,(real_zero _).mpr e] at cmp ne
  have nz : value m.mantissa ≠ 0 := by
    intro z; have e := (real_zero _).mpr z
    have cmp := h.cmp; have sign := h.sign
    cases o <;> simp [Relative,e] at cmp sign ne <;> grind
  have ulp : unit (m.exponent.val+b.val-p.val) ≤ |real m| := by
    have lower := Top.lower (a := m) (t := m.exponent.val+b.val) ⟨b.val,rfl,len⟩ nz
    have t := unit_mono.mpr (show m.exponent.val+b.val-p.val+1 ≤ m.exponent.val+b.val by omega)
    rw [unit_add _ 1,show unit 1 = 2 by simp [unit]] at t; linarith
  have xlo := abs_sub_abs_le_abs_sub (real m) x
  have xhi := abs_sub_abs_le_abs_sub x (real m); rw [abs_sub_comm x] at xhi
  have pos := (unit_pos _).trans_le (abs_fit_exp nz)
  have low := small.lo (abs_pos.mp (by linarith))
  have high := small.hi
  have l : unit (-(limit:ℤ)) ≤ unit (m.exponent.val+limit+1) := by
    rw [unit_add _ 1,show unit 1 = 2 by simp [unit]]; linarith [real_upper bd.fit]
  have u : unit m.exponent.val ≤ unit ((limit:ℤ)+1) := by
    rw [unit_add _ 1,show unit 1 = 2 by simp [unit]]; linarith [abs_fit_exp nz]
  rw [unit_mono] at l u; have := limit_eq; omega
end Verin.Verified.Enclosure
