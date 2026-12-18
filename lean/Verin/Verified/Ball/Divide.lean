module
public import Verin.Verified.Ball.Fraction
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer dyadic scaled rounding
namespace Verin.Verified.Enclosure

structure Prepared (x : ℝ) (p : Nat) (z : Scaled × Bool) : Prop where
  good : valid z.1.mantissa
  cap : workspace (limbs z.1.mantissa)
  safe : z.1.exponent.val ≤ 2^120
  inp : Input (value z.1.mantissa) z.1.exponent.val z.2 p x

theorem sign_quotient (q : Integer) (hq : valid q) (neg : Bool) :
    (if neg then Integer.negate q else ok q)
    ⦃ m => valid m ∧ value m = if neg then -value q else value q ⦄ := by
  cases neg
  · simp [hq]
  · exact negate_spec _ hq

theorem required_shift (l w : I128) (hl : 0 ≤ l.val) (_hw : 0 ≤ w.val) :
    (if l < w then w-l else ok 0#i128) ⦃ s => s.val = max 0 (w.val-l.val) ⦄ := by
  split
  · step; scalar_tac
  · simp only [spec_ok]; scalar_tac

macro "wide_cast " i:ident h:ident : tactic =>
  `(tactic| (apply spec_bind (UScalar.hcast_inBounds_spec .I128 _ (by scalar_tac)); intro $i $h))
macro "signed_cast " i:ident h:ident : tactic =>
  `(tactic| (apply spec_bind (IScalar.cast_inBounds_spec .I128 _ (by scalar_tac)); intro $i $h))

set_option maxHeartbeats 1800000 in
theorem divide_magnitudes (a b : Integer) (ha : valid a) (hb : valid b) (pa : 0 < value a)
    (pb : 0 < value b) (fa : (value a).natAbs < 2^(8*limit)) (fb : (value b).natAbs < 2^(8*limit))
    (f g : I128) (cf : |f.val| ≤ 2^80) (cg : |g.val| ≤ 2^80) (neg : Bool)
    (p : U64) (hp : p.val ≤ limit) (run : Exec) (hr : ready (some run)) :
    rounded.divide_magnitudes a f b g neg p run
      ⦃ success (Prepared (orient neg ((value a:ℝ)/value b)*unit (f.val-g.val)) p.val) ⦄ := by
  have la := bits_le ha fa; have lb := bits_le hb fb
  have sz := space; have lim := limit_eq.le; have lp : 2 ≤ limit := by rw [limit_eq]; decide
  rw [abs_le] at cf cg
  unfold rounded.divide_magnitudes
  apply spec_bind (length b hb (cap_of hb fb (capacity (by omega)))); intro j hj
  have lj := hj.le fb
  wide_cast dj hdj; wide_cast dp hdp
  step as ⟨t,ht⟩; step as ⟨w,hw⟩
  apply spec_bind (length a ha (cap_of ha fa (capacity (by omega)))); intro i hi
  have li := hi.le fa
  wide_cast l hl
  apply spec_bind (required_shift l w (by omega) (by omega)); intro s hs
  have ls : 0 ≤ s.val ∧ s.val ≤ 10*limit := by omega
  step as ⟨total,htotal⟩; step as ⟨mx,hmx⟩
  split
  · simp
  apply spec_bind (IScalar.hcast_inBounds_spec .U64 s (by scalar_tac)); intro k hk
  apply spec_bind (left a ha k (by omega)); rintro n ⟨hn,en⟩
  have ln := shift_size hn en
  apply spec_bind (divide_floor_spec n b hn hb pb.ne' (by omega) (by omega) run hr)
  rintro _ ⟨q,r,rfl,hq,hrr,law⟩; rw [en] at law
  simp [core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (sign_quotient q hq neg); rintro m ⟨hm,em⟩
  step as ⟨diff,hd⟩; step as ⟨e,he⟩
  rw [zero_eq _ hrr]; simp only [bind_ok,spec_ok,success_ok]
  have hqbig := floor_large (p := p.val) pa pb hi hj (by omega) law
  have bounds := floor_bounds (mul_pos pa (by positivity)) pb law
  have le := limbs_mono (y := n) hm (by rw [en,em]; split <;> omega)
  refine ⟨hm,?_,?_,?_⟩
  · change workspace (limbs m); unfold workspace; omega
  · change e.val ≤ _; omega
  · simp only [em,he,hd,← hk]; exact fraction_input _ _ _ pb law hqbig
end Verin.Verified.Enclosure
