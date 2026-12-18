module
public import Verin.Verified.Ball.Range
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer dyadic scaled rounding
namespace Verin.Verified.Enclosure

theorem abs_round (d : D) (h : Canonical d) (c : workspace (limbs d.mantissa)) :
    (do let v ← dyadic.Dyadic.abs d; ball.bounds.upper v) ⦃ success (Upper |real d|) ⦄ := by
  simp only [dyadic.Dyadic.abs,Aeneas.Std.bind_assoc]
  apply spec_bind (absolute _ h.mant); rintro m ⟨hm,em⟩; rw [bind_ok]
  have e : (value m).natAbs = (value d.mantissa).natAbs := by
    rw [em]; rcases le_total 0 (value d.mantissa) with p|p
    · rw [abs_of_nonneg p]
    · rw [abs_of_nonpos p,Int.natAbs_neg]
  have hc : Canonical ⟨m,d.exponent⟩ := by
    refine ⟨hm,?_⟩; rcases h.reduced with ⟨z,f⟩|odd
    · exact .inl ⟨by simp [em,z],f⟩
    · exact .inr (e.symm ▸ odd : (value m).natAbs%2 = 1)
  have eq : real ⟨m,d.exponent⟩ = |real d| := by simp [real,em,abs_mul,abs_of_pos (unit_pos _)]
  unfold ball.bounds.upper
  take_ok (dyadic_round _ hc (c.down (limbs_mono hm e.le)) rp .TowardPositiveInfinity) with z hz
  rw [eq] at hz; cases z; simp; exact upper_of hz (abs_nonneg _)

theorem integer_ball (a : Integer) (ha : valid a) (fa : (value a).natAbs < 2^limit) (p : U64)
    (hp : p.val ≤ limit) : ball.Ball.from_integer a p ⦃ success (Holds (value a)) ⦄ := by
  unfold ball.Ball.from_integer
  apply spec_bind (from_integer a ha (by omega) fa); rintro d ⟨hd,fd,ed,lo,hi⟩
  have bd : Bounded d := ⟨hd,fd⟩
  take_ok (dyadic_round d hd bd.cap p .Nearest) with z hz
  obtain ⟨m,o⟩ := z; rw [ed] at hz; simp [equal_dir]; have bm : Bounded m := hz.bounded hp
  split
  · rename_i eq; subst o; have e : real m = value a := hz.cmp
    apply spec_bind (point m bm); intro v hv; simp only [spec_ok,success_ok]; rwa [e] at hv
  rename_i ne
  have range := exp_range hz hp ne (of_integer fa)
  apply spec_bind (scaled_neg _ bd.light); rintro t ⟨ht,et,vt⟩
  apply spec_bind (scaled_add _ _ bm.light ht (by unfold close; rw [et,widen_exp,widen_exp]; omega))
  intro s hs
  unfold Scaled.into_dyadic
  take_ok (normalize _ hs.good hs.cap _ (by have := hs.safe; omega)) with v hv
  rw [← Aeneas.Std.bind_assoc (x := dyadic.Dyadic.abs v)]
  take_ok (abs_round v hv.toCanonical (hs.cap.down (limbs_mono hv.mant hv.size))) with r hr
  have e : real v = real m - value a := by rw [hv.eq]; change scaledValue s = _; rw [hs.eq,vt,widen_real,widen_real,ed,sub_eq_add_neg]
  simp only [spec_ok,success_ok]; refine ⟨bm,hr.toRadius,?_⟩
  have l := hr.bound; rw [e,abs_sub_comm] at l; exact l
end Verin.Verified.Enclosure
