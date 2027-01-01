module
public import Verin.Verified.Ball.Endpoint
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer dyadic scaled rounding
namespace Verin.Verified.Enclosure

open rational

theorem rat_le {a b : Rational} {i j : Nat} (ha : Fits a i) (hb : Fits b j) (fit : i+j ≤ 64*limit) :
    core.cmp.PartialOrd.le.trait_default Rational.Insts.CoreCmpPartialOrdRational a b =
      ok (decide ((ratValue a:ℝ) ≤ ratValue b)) := by
  have h := rational_partial_cmp_spec a b ha.toNormal hb.toNormal (by
    have := ha.width_le; have := hb.width_le; have := space; omega)
  simp only [core.cmp.PartialOrd.le.trait_default,core.cmp.PartialOrd.le.default,core.cmp.PartialOrd.le_body]
  cases e : Rational.Insts.CoreCmpPartialOrdRational.partial_cmp a b <;> simp [e] at h
  simp [h,compare_lt_iff_lt,_root_.le_iff_lt_or_eq]

theorem member {x a} (h : Holds x a) (f : Regular a) {r} (hr : Fits r limit) :
    ball.Ball.contains a r ⦃ b => b = true ↔ contains a (ratValue r) ⦄ := by
  unfold ball.Ball.contains; apply spec_bind (enclosure h f)
  rintro ⟨l,u⟩ ⟨hl,hu,el,eu⟩; simp only at hl hu el eu
  have := limit_eq
  simp [rat_le hl hr (by omega),rat_le hr hu (by omega),el,eu,bind_ok,interval,Set.mem_Icc]
  split <;> simp_all

theorem compare_ball {a b x y} (ha : Holds x a) (hb : Holds y b) (fa : Regular a) (fb : Regular b) :
    ball.Ball.compare a b ⦃ o => ∀ c, o = some c → Relative x y c ⦄ := by
  have ax := abs_le.mp ha.mem; have by' := abs_le.mp hb.mem
  unfold ball.Ball.compare
  apply spec_bind (far ha.mid hb.mid); rintro (_|_) - <;> simp only [Bool.false_eq_true,ite_true,ite_false]
  swap
  · simp
  apply spec_bind (far ha.rad.bd hb.rad.bd); rintro (_|_) - <;> simp only [Bool.false_eq_true,ite_true,ite_false]
  swap
  · simp
  apply spec_bind (far ha.mid ha.rad.bd); rintro (_|_) - <;> simp only [Bool.false_eq_true,ite_true,ite_false]
  swap
  · simp
  apply spec_bind (far hb.mid hb.rad.bd); rintro (_|_) - <;> simp only [Bool.false_eq_true,ite_true,ite_false]
  swap
  · simp
  apply spec_bind (far ha.mid hb.rad.bd); rintro (_|_) - <;> simp only [Bool.false_eq_true,ite_true,ite_false]
  swap
  · simp
  apply spec_bind (far hb.mid ha.rad.bd); rintro (_|_) - <;> simp only [Bool.false_eq_true,ite_true,ite_false]
  swap
  · simp
  simp only [of_eq,bind_ok]
  apply spec_bind (scaled_neg _ hb.mid.light); rintro t ⟨ht,et,vt⟩
  apply spec_bind (dyadic_sum ha.mid hb.mid fa.1 fb.1 t ht et (by simp [vt])); rintro d ⟨hd,ed⟩
  apply spec_bind (dyadic_sum ha.rad.bd hb.rad.bd fa.2 fb.2 _ hb.rad.bd.light rfl (by simp)); rintro s ⟨hs,es⟩
  rw [vt,widen_real] at ed; rw [widen_real] at es
  apply spec_bind (scaled_neg _ hs.light); rintro n ⟨hn,en,vn⟩
  apply spec_bind (scaled_add _ _ hd.light hn (near hd.exp (by rw [en]; exact hs.exp))); intro u hu
  apply spec_bind (scaled_sign u hu.good); intro i hi
  split
  · have p := hi.2.2.mp (by scalar_tac); rw [hu.eq,vn,ed,es] at p
    simp [Relative]; linarith
  apply spec_bind (scaled_add _ _ hd.light hs.light (near hd.exp hs.exp)); intro v hv
  apply spec_bind (scaled_sign v hv.good); intro j hj
  split
  · have p := hj.1.mp (by scalar_tac); rw [hv.eq,ed,es] at p
    simp [Relative]; linarith
  apply spec_bind (scaled_sign d hd.light.good); intro k hk
  split
  · have e := hk.2.1.mp (by scalar_tac)
    apply spec_bind (scaled_sign s hs.light.good); intro l hl
    split
    · have z := hl.2.1.mp (by scalar_tac)
      simp [Relative]; linarith
    · simp
  · simp

theorem singleton {a x} (h : Holds x a) : ball.Ball.is_exact a ⦃ b => b = true → real a.midpoint = x ⦄ := by
  simp [ball.Ball.is_exact,is_zero h.rad.bd]; have := abs_le.mp h.mem; intro; linarith

theorem from_parts (m : Integer) (hm : valid m) (fit : (value m).natAbs < 2^limit) (e : I64) :
    dyadic.Dyadic.from_parts m e ⦃ success (fun d => Bounded d ∧ real d = value m * unit e.val) ⦄ := by
  unfold dyadic.Dyadic.from_parts; signed_cast i hi
  apply spec_mono (normalize m hm (cap_of hm fit (capacity (by omega))) i (by scalar_tac))
  intro r h d ed; have t := h d ed
  exact ⟨⟨t.toCanonical,t.size.trans_lt fit⟩,by rw [t.eq,hi]⟩
/-- The four integers read out by the enclosure codec describe an interval
    that still contains the input point. -/
theorem parts {x a} (h : Holds x a) :
    (do let m ← ball.Ball.impl.midpoint a
        let r ← ball.Ball.impl.radius a
        let u ← dyadic.Dyadic.impl.mantissa m
        let e ← dyadic.Dyadic.impl.exponent m
        let v ← dyadic.Dyadic.impl.mantissa r
        let f ← dyadic.Dyadic.impl.exponent r
        ok (u,e,v,f)) ⦃ t => |x - value t.1 * unit t.2.1.val| ≤ value t.2.2.1 * unit t.2.2.2.val ⦄ := by
  simp only [ball.Ball.impl.midpoint,ball.Ball.impl.radius,dyadic.Dyadic.impl.mantissa,
    dyadic.Dyadic.impl.exponent,bind_ok,spec_ok]
  exact h.mem
end Verin.Verified.Enclosure
