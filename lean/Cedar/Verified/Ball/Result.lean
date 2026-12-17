module
public import Cedar.Verified.Ball.Direction
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

theorem output_grid {d : D} {p b q : Nat} {f : ℤ} {neg : Bool}
    (y : real d = orient neg (q*unit f)) (lo : 2^p ≤ 2*q)
    (s : Span (value d.mantissa).natAbs b) : unit f ≤ unit (d.exponent.val + b - p) := by
  have big : unit (f+p) ≤ 2*|real d| := by
    have e : |orient neg (q*unit f)| = q*unit f := by
      cases neg <;> simp only [orient,Bool.false_eq_true,ite_false,ite_true,abs_neg,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (unit_pos _).le)]
    rw [y,e,unit_add,unit_nat,← mul_assoc,mul_comm (unit f)]
    apply mul_le_mul_of_nonneg_right _ (unit_pos _).le; exact_mod_cast lo
  have hi := real_upper (d := d) s.1
  have lt : unit (f+p) < unit (d.exponent.val+b+1) := by
    rw [unit_add _ 1,show unit 1 = 2 by simp [unit]]; linarith
  rw [unit_mono]; have h := mt unit_mono.mpr (_root_.not_le.mpr lt); omega

def bump (q : Nat) (up : Bool) := q + if up then 1 else 0

theorem finish_round {n p s : Nat} {e : ℤ} {neg half rest : Bool} {x : ℝ}
    (g : Grid n p s e neg half rest x) (pos : 0 < p) (mode : Rounding)
    (odd up : Bool) (eu : up = choose mode neg half rest odd)
    (z : Integer) (ez : value z = signed neg (bump (n/2^s) up))
    (d : D) (hd : Normalized z (e+s) d) :
    Rounded x p mode (d,direction neg up (half || rest)) := by
  let q := n/2^s
  let u := unit (e+s)
  have lo : 2^p ≤ 2*q := g.bound
  have hi : q < 2^p := g.small
  have posq : 0 < q := by have := Nat.two_pow_pos p; omega
  have y : real d = orient neg (bump q up * u) := by
    rw [hd.eq,ez,cast_signed]; unfold u q; cases neg <;> simp [orient]
  have y' : real d = orient neg (q*u+(if up then u else 0)) := by
    rw [y]; cases up <;> simp [bump,add_mul]
  obtain ⟨r,er,a,b,c,h,t⟩ := g.data
  have qp := mul_pos (show (0:ℝ) < q by exact_mod_cast posq) (unit_pos (e+s))
  have res := choose_spec mode neg half rest odd _ r _ qp a b c h t
  dsimp only at res
  rw [← eu,← y',← er] at res
  refine ⟨hd.toCanonical,hd.short pos ?_,res.1,⟨res.2.1,res.2.2.1⟩,?_⟩
  · rw [ez]; change (signed neg (bump q up)).natAbs ≤ _
    cases neg <;> cases up <;> simp [signed,bump] <;> omega
  · intro k sk
    have le := output_grid (p := p) y (by unfold bump; omega) sk
    exact ⟨res.2.2.2.1.trans_le le,directed_mono res.2.2.2.2 le⟩
end Cedar.Verified.Enclosure
