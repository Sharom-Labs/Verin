module
public import Verin.Verified.Ball.Far
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer dyadic scaled rounding
namespace Verin.Verified.Enclosure

theorem Top.unique {a t u} (h : Top a t) (k : Top a u) : t = u := by
  obtain ⟨b,rfl,hb⟩ := h.len; obtain ⟨c,rfl,hc⟩ := k.len
  have := hb.le hc.1; have := hc.le hb.1; omega

theorem sort_spec (a b : D) (ha : Bounded a) (hb : Bounded b)
    (na : value a.mantissa ≠ 0) (nb : value b.mantissa ≠ 0)
    (i j : I128) (hi : Top a i.val) (hj : Top b j.val) :
    (if i ≥ j then ok (a,b) else ok (b,a)) ⦃ t => Bounded t.1 ∧ Bounded t.2 ∧
    value t.1.mantissa ≠ 0 ∧ value t.2.mantissa ≠ 0 ∧ real a+real b = real t.1+real t.2 ∧
    ∀ u v, Top t.1 u → Top t.2 v → v ≤ u ⦄ := by
  split
  · simp only [spec_ok]; exact ⟨ha,hb,na,nb,trivial,fun _ _ h k => by rw [h.unique hi,k.unique hj]; scalar_tac⟩
  · simp only [spec_ok]; exact ⟨hb,ha,nb,na,add_comm _ _,fun _ _ h k => by rw [h.unique hj,k.unique hi]; scalar_tac⟩

theorem floor_spec (e : I64) (g : I128) :
    (if IScalar.cast .I128 e < g then ok (IScalar.cast .I128 e) else ok g)
      ⦃ f => f.val = min e.val g.val ⦄ := by
  split <;> simp only [spec_ok] <;> scalar_tac

theorem tiny_spec (b : D) (hb : Bounded b) :
    (do let neg ← dyadic.Dyadic.is_negative b
        if neg then Integer.from_i64 (-1)#i64 else Integer.ONE)
    ⦃ m => m = if value b.mantissa < 0 then ⟨.Small (-1)#i64⟩ else ⟨.Small 1#i64⟩ ⦄ := by
  simp [dyadic.Dyadic.is_negative,negative_eq _ hb.mant,Integer.from_i64,Integer.small,Integer.ONE]; split <;> simp

set_option maxHeartbeats 1200000 in
theorem add_round (x y : D) (hx : Bounded x) (hy : Bounded y) (p : U64) (hp : p.val ≤ limit) (mode : Rounding) :
    rounded.Dyadic.add_rounded x y p mode ⦃ success (Rounded (real x+real y) p.val mode) ⦄ := by
  simp only [rounded.Dyadic.add_rounded,dyadic.Dyadic.is_zero,zero_eq _ hx.mant,zero_eq _ hy.mant,
    bind_ok,decide_eq_true_eq,dyadic.Dyadic.impl.exponent,of_eq]
  split
  · simp
  split
  · rw [(real_zero x).mpr (by assumption),zero_add]; exact dyadic_round y hy.toCanonical hy.cap p mode
  rename_i nx; split
  · rw [(real_zero y).mpr (by assumption),add_zero]; exact dyadic_round x hx.toCanonical hx.cap p mode
  rename_i ny
  apply spec_bind (top x hx); intro i hi
  apply spec_bind (top y hy); intro j hj
  apply spec_bind (sort_spec x y hx hy nx ny i j hi hj)
  rintro ⟨a,b⟩ ⟨ha,hb,na,nb,eq,order⟩; simp only at ha hb na nb eq order
  rw [eq]
  apply spec_bind (top a ha); intro t ht
  have ra := ht.range ha; have lim := limit_eq
  apply spec_bind (UScalar.hcast_inBounds_spec .I128 p (by scalar_tac)); intro r hr
  step as ⟨d,hd⟩; step as ⟨g,hg⟩; step as ⟨e,he⟩
  rw [he]; apply spec_bind (floor_spec _ _); intro f hf
  apply spec_bind (top b hb); intro v hv
  have rb := hv.range hb; have le := order _ _ ht hv
  split
  · rw [← Aeneas.Std.bind_assoc (x := dyadic.Dyadic.is_negative b), Aeneas.Std.bind_assoc]
    apply spec_bind (tiny_spec b hb); intro m hm
    step as ⟨u,hu⟩
    rw [hm]
    have light : Light (proxy b u) := by
      refine ⟨?_,?_,?_,?_⟩
      · unfold proxy; split <;> trivial
      · unfold proxy; split <;> simp [limbs,limit_eq]
      · change -(2^80) ≤ u.val; scalar_tac
      · change u.val ≤ _; scalar_tac
    have near : close (widen a) (proxy b u) := by unfold close; rw [widen_exp]; simp only [proxy]; omega
    apply spec_bind (scaled_add _ _ ha.light light near); intro z hz
    apply scaled_round _ hz.good hz.cap hz.safe
    exact far_input a b na nb ht p.val u (by omega) (by omega) (hv.upper.trans_le (unit_mono.mpr (by scalar_tac))) _ hz
  · simp only [bind_ok]
    apply spec_bind (scaled_add _ _ ha.light hb.light (by unfold close; rw [widen_exp,widen_exp]; scalar_tac))
    intro z hz; apply scaled_round _ hz.good hz.cap hz.safe
    have e := hz.eq; rw [widen_real,widen_real] at e
    rw [← e]; exact exact_input _ _ _
end Verin.Verified.Enclosure
