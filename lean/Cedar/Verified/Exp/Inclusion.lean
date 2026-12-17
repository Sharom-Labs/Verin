module
public import Cedar.Verified.Exp.Hull
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Exp
open Enclosure

open Real

theorem origin {a x} (ha : Holds x a) : exponential.exact_zero a ⦃ z => z = true → x = 0 ⦄ := by
  unfold exponential.exact_zero
  apply spec_bind (singleton ha); intro b hb; cases b
  · simp
  simp [ball.Ball.impl.midpoint,Enclosure.is_zero ha.mid,hb rfl]

theorem wide_test {a : D} (h : Radius a) :
    (do let d ← dyadic.Dyadic.power_of_two (-1)#i64
        core.cmp.PartialOrd.gt.trait_default dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic a d)
      ⦃ b => b = false → real a ≤ 1/2 ⦄ := by
  apply spec_bind (power_unit _); rintro d ⟨hd,ed⟩
  simp only [core.cmp.PartialOrd.gt.trait_default,core.cmp.PartialOrd.gt.default,core.cmp.PartialOrd.gt_body,
    dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic.partial_cmp]
  have k := cmp_pos a d h.bd hd.bd h.pos hd.pos
  cases e : dyadic.Dyadic.Insts.CoreCmpOrd.cmp a d <;> simp [e] at k
  have u : unit ((-1)#i64:I64).val = 1/2 := by change unit (-1) = _; norm_num [unit]
  rw [u] at ed; simp [k,ed,compare_gt_iff_gt]

/-- Sufficient workspace for materializing endpoint and radius sums. The
    absolute width bound is needed only for the gap between exp endpoints;
    the exponential's binary order itself need not be small. -/
structure InputBall (x : ℝ) (a : B) : Prop extends Window (-1048576) 1048576 x a where
  width : real a.radius ≤ 1048576

theorem outer_bind {x p} (h : PointBound x p) {α : Type} {P : α → Prop}
    {k : core.result.Result D error.ArithmeticError → Result α}
    (next : ∀ r, success (fun a => Band p.exponent.val (p.exponent.val+↑(block+1)) a ∧ exp x ≤ real a) r →
      k r ⦃ P ⦄) : (do let u ← Integer.abs p.value
                       let v ← Integer.from_u64 p.error
                       let z ← arithmetic.Integer.add u v
                       let r ← dyadic.Dyadic.from_parts z p.exponent
                       k r) ⦃ P ⦄ := by
  have t := spec_bind (outer h) (k := k) next
  simpa only [Aeneas.Std.bind_assoc] using t

set_option maxHeartbeats 3200000 in
theorem inclusion {cache plan suggest run} (env : Environment cache plan suggest run)
    (hr : ready (some run)) {a x} (h : InputBall x a) (p : U64) :
    exponential.exponential cache plan suggest a p run ⦃ success (Holds (exp x)) ⦄ := by
  have lim := limit_eq; have eq := block_eq
  unfold exponential.exponential
  apply spec_bind (origin h.toHolds); intro z hz; cases z
  case true =>
    rw [hz rfl,exp_zero,ite_eq_left rfl]
    have o : balls.one ⦃ Holds 1 ⦄ := by unfold balls.one balls.exact; rw [Enclosure.one_eq,bind_ok]; exact one_ball
    apply spec_bind o; intro b hb; simp [hb]
  simp only [Bool.false_eq_true,ite_false,ball.Ball.impl.radius,ball.Ball.impl.midpoint,bind_ok]
  rw [← Aeneas.Std.bind_assoc (x := dyadic.Dyadic.power_of_two (-1)#i64)
    (f := fun d => core.cmp.PartialOrd.gt.trait_default dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic a.radius d)]
  apply spec_bind (wide_test h.rad); intro b hb; cases b
  case true =>
    rw [ite_eq_left rfl]
    take_ok (band_sub h.centre h.spread (by omega)) with u hu
    take_ok (point_spec env hr u (hu.1.bd (by omega)) p) with lo hlo
    take_ok (band_add h.centre h.spread (by omega)) with v hv
    take_ok (point_spec env hr v (hv.1.bd (by omega)) p) with hi hhi
    take_ok (to_ball hlo) with low hlow
    take_ok (to_ball hhi) with high hhigh
    rw [hu.2] at hlo hlow; rw [hv.2] at hhi hhigh
    exact wide hlo hhi hlow hhigh h.width h.mem
  simp only [Bool.false_eq_true,ite_false]
  take_ok (point_spec env hr a.midpoint h.mid p) with c hc
  rw [Enclosure.is_zero h.rad.bd,bind_ok]; split
  · rename_i z; have mem := h.mem; unfold contains at mem; rw [decide_eq_true_eq] at z
    rw [z,abs_nonpos_iff,sub_eq_zero] at mem; rw [mem]
    apply spec_mono (to_ball hc); intro r hr' d ed; exact (hr' d ed).toHolds
  take_ok (band_mul h.spread h.spread (by omega) (by omega) run hr) with sq hsq
  take_ok (band_add (l := -2097152) (h := 2097152) (h.spread.mono (by omega) (by omega)) (hsq.1.mono (by omega) (by omega)) (by omega)) with g hg
  apply outer_bind hc
  intro r hr'; cases r with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok y =>
    have hy := success_ok.mp hr'; simp
    take_ok (band_mul hy.1 hg.1 (by omega) (by omega) run hr) with s hs
    take_ok (to_ball hc) with centre hcentre
    apply widen_spec (hcentre.mono (by omega) (by omega)) hs.1 (by omega)
    rw [hs.2,hg.2,hsq.2]; have pos := h.rad.pos
    exact (growth pos h.mem (hb rfl)).trans (mul_le_mul_of_nonneg_right hy.2 (by positivity))

/-- A mutex may return a freshly computed or previously stored entry, including
    one from another run. It must retain the scale and truncate by the scale
    difference. This interface mentions no real numbers or error estimates. -/
def Provenance (w : U64) (v : Integer) : Prop :=
  ∃ (previous : Exec) (s k : U64) (z : Integer), ready (some previous) ∧
    s.val ≤ limit ∧ s.val = w.val + k.val ∧
    constants.compute_logarithm_of_two s previous = ok (.Ok z) ∧
    fixed.shift_right z k = ok v

/-- Inclusion with only a provenance assumption on the cache, not a bound on
    the supplied integer. Both the computation and truncation are extracted. -/
theorem cached_inclusion {run} (hr : ready (some run)) {cache : cachedType} {plan suggest}
    (lookup : ∀ w : U64, w.val ≤ 1048576 → cache w run ⦃ success (Provenance w) ⦄)
    (tuning : ∀ (i : I64) (p : U64), i.val ≤ 62 → p.val ≤ 1048576 → plan i p ⦃ _ => True ⦄)
    (proposal : ∀ m i a b, suggest m i a b run ⦃ success (fun _ => True) ⦄)
    {x a} (h : InputBall x a) (p : U64) :
    exponential.exponential cache plan suggest a p run ⦃ success (Holds (exp x)) ⦄ := by
  apply inclusion ⟨?_,tuning,proposal⟩ hr h
  intro w hw
  apply spec_mono (lookup w hw); intro r t v e
  obtain ⟨previous,s,k,z,hp,hs,es,computed,shifted⟩ := t v e
  have l := compute_log_two s hs previous hp
  rw [computed,spec_ok,success_ok,es] at l
  have c := cache_hit k l (by omega)
  rwa [shifted,spec_ok] at c
end Cedar.Verified.Exp
