module
public import Verin.Verified.Exp.Reduction
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Exp
open Enclosure

open Real

/-- Cache coherence is the only numerical obligation of the environment.
    Planning and integer selection may return *any* values. -/
structure Environment (cache : cachedType) (plan : planType) (suggest : suggestType) (run : Exec) : Prop where
  lookup : ∀ w : U64, w.val ≤ 1048576 → cache w run ⦃ success (LogApprox w.val 3) ⦄
  tuning : ∀ (i : I64) (p : U64), i.val ≤ 62 → p.val ≤ 1048576 → plan i p ⦃ _ => True ⦄
  proposal : ∀ m i a b, suggest m i a b run ⦃ success (fun _ => True) ⦄

theorem sub_cap {a b r : Integer} (ha : limbs a ≤ 3*limit) (hb : limbs b ≤ 3*limit)
    (h : valid r) (e : value r = value a - value b) : workspace (limbs r) := by
  have x := (limbs_bound a).trans_le (weight_mono ha)
  have y := (limbs_bound b).trans_le (weight_mono hb)
  have fit : (value r).natAbs < weight (3*limit+1) := by
    rw [weight_add,show weight 1 = 2^64 by rfl]; omega
  have := limbs_le h fit; have := space; have := limit_eq; unfold workspace; omega

theorem zero_point : PointBound 0 ⟨⟨.Small 1#i64⟩,0#u64,0#i64⟩ := by
  refine ⟨trivial,?_,⟨0,by norm_num,by scalar_tac,by scalar_tac⟩,?_⟩
  · change 1 < 2^block; exact one_lt_pow₀ (by decide) (by have := block_eq; omega)
  · simp [value,unit]

set_option maxHeartbeats 2400000 in
theorem point_spec {cache plan suggest run} (env : Environment cache plan suggest run)
    (hr : ready (some run)) (m : D) (hm : Bounded m) (p : U64) :
    exponential.point cache plan suggest m p run ⦃ success (PointBound (real m)) ⦄ := by
  have lim := limit_eq; have sp := space
  simp only [exponential.point,Enclosure.is_zero hm,bind_ok,decide_eq_true_eq,dyadic.Dyadic.impl.exponent]
  split
  · rename_i eq; rw [eq]; simp [Integer.ONE,Integer.small,zero_point]
  split
  · simp
  have he : m.exponent.val ≤ 62 := by scalar_tac
  rename_i nz _
  have top_ok : balls.top m ⦃ _ => True ⦄ := by
    simp only [balls.top,Enclosure.is_zero hm,bind_ok,decide_eq_true_eq,nz,ite_false,
      dyadic.Dyadic.impl.exponent,dyadic.Dyadic.impl.mantissa]
    apply spec_bind (length _ hm.mant hm.cap); intro n hn
    have sn := hn.le hm.fit
    apply spec_bind (UScalar.hcast_inBounds_spec .I64 n (by scalar_tac)); intro j hj
    step as ⟨v,hv⟩
  apply spec_bind top_ok; intro i _; split
  · simp
  step as ⟨v,hv⟩; split
  · simp
  apply spec_bind (env.tuning i p (by scalar_tac) (by scalar_tac)); rintro ⟨w,s⟩ _; simp
  split
  · simp
  have hw : w.val ≤ 1048576 := by scalar_tac
  split
  · simp
  have hs : s.val ≤ w.val := by scalar_tac
  apply spec_bind (from_dyadic m hm w (by omega) (by omega)); intro x hx
  take_ok (env.lookup w hw) with l hl
  take_ok (env.proposal m i x l) with k hk
  simp only [Integer.from_i64,Integer.small,bind_ok]
  let a : Integer := ⟨.Small k⟩
  have ka : limbs a ≤ 1 := by simp [limbs,a]; split <;> omega
  have ll := bits_le hl.good (hl.size (by norm_num))
  apply spec_bind (multiply_spec l a hl.good trivial run hr (by omega))
  rintro _ ⟨y,rfl,hy,ey⟩; simp only [bind_ok]
  have ly := product_limbs hy ey; have lx := hx.small
  apply spec_bind (integer_subtract_spec x y hx.good hy (has_room (by omega)) (has_room (by omega)))
  rintro r ⟨hr',er⟩; have cap := sub_cap lx (by omega : limbs y ≤ 3*limit) hr' er
  rw [ey] at er
  have len : fixed.bits r ⦃ b => Span (value r).natAbs b.val ⦄ := length _ hr' cap
  cases eq : fixed.bits r <;> simp [eq] at len
  rename_i b; simp only [bind_ok]; split
  · simp
  have lt : b.val < w.val := by scalar_tac
  apply spec_bind (perturb k); intro d hd
  apply spec_bind (within d w); intro v hv; cases v
  · simp
  rw [ite_eq_left rfl]
  have red := reduction hx hl k.val er (twice_fit len.1 lt) hd (hv rfl)
  take_ok (evaluate_spec r hr' (has_room (by have := cap.1; omega)) w s (by omega) hs b eq len.1 lt run hr) with z hz
  obtain ⟨m',e⟩ := z
  exact finish_spec m' e d k w hw (by scalar_tac) red hz
end Verin.Verified.Exp
