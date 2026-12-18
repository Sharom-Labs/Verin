module
public import Verin.Verified.Atan.Divide
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Atan
open Enclosure Exp Real

open constants

def Angle (x : ℝ) (w : Nat) (v : Integer × U64) :=
  Approx w (arctan x) v.2.val v.1 ∧ v.2.val ≤ 8*limit+5

theorem combine {w : Nat} {x y z : ℝ} {a b : Integer} {e : U64}
    (hw : w ≤ limit) (ha : Approx w (arctan y) e.val a) (se : e.val ≤ 8*limit+1)
    (err : |arctan z+arctan y-arctan x| * 2^w ≤ 1)
    (g : U64) (lg : g.val ≤ 3) (hb : Approx w (arctan z) g.val b) :
    (do let v ← arithmetic.Integer.add b a
        let t ← e + 1#u64
        let d ← t + g
        ok (core.result.Result.Ok (v,d))) ⦃ success (Angle x w) ⦄ := by
  have lim := limit_eq; have sp := space
  have la := bits_le ha.good (size ha (by exact_mod_cast (show e.val ≤ 2^32 by omega)))
  have lb := bits_le hb.good (size hb (by exact_mod_cast (show g.val ≤ 2^32 by omega)))
  apply spec_bind (integer_add_spec b a hb.good ha.good (has_room (by omega)) (has_room (by omega)))
  rintro v ⟨hv,ev⟩; step as ⟨t,ht⟩; step as ⟨d,hd⟩
  simp only [success_ok,Angle]; refine ⟨⟨hv,?_⟩,by omega⟩
  rw [ev,Int.cast_add,hd,ht]; push_cast
  rw [← abs_of_pos (by positivity : (0:ℝ)<2^w),← abs_mul] at err
  rw [abs_le]; constructor <;> linarith [(abs_le.mp ha.close).1,(abs_le.mp ha.close).2,
    (abs_le.mp hb.close).1,(abs_le.mp hb.close).2,(abs_le.mp err).1,(abs_le.mp err).2]

theorem index (z : Integer) : Integer.to_i64 z ⦃ r => ∀ i, r = some i → i.val = value z ⦄ := by
  rcases z with ⟨i|b⟩ <;> simp [Integer.to_i64,value]

set_option maxHeartbeats 3000000 in
theorem reduce {cache eighth plan run} (env : Environment cache eighth plan run) (hr : ready (some run))
    {x : Integer} (w : U64) (pw : 8 ≤ w.val) (hw : w.val ≤ 1048576) (hx : UnitArg w.val x) :
    inverse_tangent.reduced cache eighth x w run ⦃ success (Angle (reduced x w.val) w.val) ⦄ := by
  have lim := limit_eq; have sp := space; have lx := hx.fit
  unfold inverse_tangent.reduced fixed.shift_left
  step as ⟨i,hi⟩
  apply spec_bind (pow_two i (by omega)); rintro h ⟨hh,rh,eh⟩
  have lh := bits_le hh (n := i.val+1) (by rw [eh,Int.natAbs_pow]; exact Nat.pow_lt_pow_right (by decide) (by omega))
  apply spec_bind (left x hx.good 3#u64 (by scalar_tac)); rintro t ⟨ht,et⟩; have lt := shift_size ht et
  apply spec_bind (integer_add_spec t h ht hh (has_room (by scalar_tac)) rh); rintro a ⟨ha,ea⟩
  have la := sum_limbs ha ea
  apply spec_bind (truncation a ha (has_room (by scalar_tac)) w); rintro q ⟨_,eq⟩
  apply spec_bind (index q); intro o ho; cases o with
  | none => simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some k =>
    simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    split
    · simp
    split
    · simp
    apply spec_bind (IScalar.hcast_inBounds_spec .U64 k (by scalar_tac)); intro j hj
    have lj : j.val ≤ 8 := by scalar_tac
    have near : |8*reduced x w.val-j.val| ≤ 1/2 := by
      have r := ho k rfl; rw [eq,ea,et,eh,hi] at r
      have e : (j.val:ℤ) = k.val := by scalar_tac
      simpa [reduced] using nearest pw hx.pos (e.trans r)
    apply spec_bind (pow_two w (by omega)); rintro u ⟨hu,ru,eu⟩
    have lu := bits_le hu (n := w.val+1) (by rw [eu,Int.natAbs_pow]; exact Nat.pow_lt_pow_right (by decide) (by omega))
    apply spec_bind (unsigned j); rintro m ⟨hm,lm,em,_⟩
    apply spec_bind (multiply_spec u m hu hm run hr (by omega)); rintro _ ⟨v,rfl,hv,ev⟩; simp only [bind_ok]
    have lv := product_limbs hv ev
    apply spec_bind (integer_subtract_spec t v ht hv (has_room (by scalar_tac)) (has_room (by omega))); rintro b ⟨hb,eb⟩
    have lb : limbs b ≤ 3*limit+1 := by
      have a1 := (limbs_bound t).trans_le (weight_mono (by scalar_tac : limbs t ≤ 3*limit))
      have b1 := (limbs_bound v).trans_le (weight_mono (by omega : limbs v ≤ 3*limit))
      apply limbs_le hb; rw [eb,weight_add,show weight 1 = 2^64 by rfl]; omega
    apply spec_bind (left u hu 3#u64 (by scalar_tac)); rintro r ⟨hr',er⟩; have lr := shift_size hr' er
    apply spec_bind (multiply_spec x m hx.good hm run hr (by omega)); rintro _ ⟨f,rfl,hf,ef⟩; simp only [bind_ok]
    have lf := product_limbs hf ef
    apply spec_bind (integer_add_spec r f hr' hf (has_room (by scalar_tac)) (has_room (by omega))); rintro d ⟨hd,ed⟩
    have ld := sum_limbs hd ed
    take_ok (residue hx.pos hb hd (by omega) (by scalar_tac) w (by omega) pw run hr near
      (by rw [eb,et,ev,eu,em]; rfl) (by rw [ed,er,eu,ef,em]; rfl)) with z hz
    take_ok (alternating_spec z hz.1 w (by omega) pw hz.2.1 run hr) with pair hp
    obtain ⟨s,e⟩ := pair; obtain ⟨hs,se⟩ := hp; simp only at hs se; simp
    have finish {b : Integer} := combine (b := b) (by omega : w.val ≤ limit) hs se hz.2.2
    split
    · simp only [Integer.ZERO,Integer.small,bind_ok] at *
      exact finish 0#u64 (by decide) ⟨trivial,by simp [value]⟩
    · step as ⟨g,hg⟩; obtain ⟨_,_,tr⟩ := env.pi
      take_ok (Trig.cached tr g (by omega)) with v hv
      rw [hg] at hv; apply finish CONSTANT_ERROR (by unfold CONSTANT_ERROR; decide)
      change Approx _ (arctan ((↑(8:Nat):ℝ)/8)) _ _
      simpa [CONSTANT_ERROR] using quarter hv (by omega : 2 ≤ w.val)
    · rename_i _ nz ne
      have pj : 1 ≤ j.val := by by_contra! h; apply nz; apply UScalar.eq_of_val_eq; exact (show j.val = 0 by omega)
      have sj : j.val ≤ 7 := by by_contra! h; apply ne; apply UScalar.eq_of_val_eq; exact (show j.val = 8 by omega)
      take_ok (cached env j w pj sj hw) with v hv
      exact finish CONSTANT_ERROR (by unfold CONSTANT_ERROR; decide) (by simpa [CONSTANT_ERROR] using hv)
end Verin.Verified.Atan
