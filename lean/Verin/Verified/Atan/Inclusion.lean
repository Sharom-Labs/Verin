module
public import Verin.Verified.Atan.Point
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Atan
open Enclosure Exp Real

/-- Real inverse tangent for every member of the input. The extracted guards
    bound work and alignment, so even an intermediate quotient needs only Holds. -/
theorem inclusion {cache eighth plan run} (env : Environment cache eighth plan run) (hr : ready (some run))
    {x a} (h : Holds x a) (p : U64) : inverse_tangent.inverse_tangent cache eighth plan a p run
    ⦃ success (Holds (arctan x)) ⦄ := by
  have := limit_eq
  simp only [inverse_tangent.inverse_tangent,ball.Ball.impl.midpoint,ball.Ball.impl.radius,Enclosure.is_zero h.mid,
    dyadic.Dyadic.impl.exponent,bind_ok,decide_eq_true_eq]
  split
  · rename_i e; rw [zero_def,bind_ok]; apply new_ball _ _ zero_bound h.rad.bd
    have t := (lip x (real a.midpoint)).trans h.mem; simpa [e] using t
  rename_i nz
  split
  · simp
  split
  · simp
  split
  · simp
  have spread : Band (-4194304) 4194334 a.radius := by
    refine ⟨h.rad.toCanonical,on_grid (by scalar_tac),?_⟩
    exact (real_upper h.rad.short).trans_le (unit_mono.mpr (by scalar_tac))
  apply spec_bind (env.tuning _ p); intro w _; split
  · simp
  split
  · simp
  take_ok (Atan.point env hr h.mid (by scalar_tac) nz w (by scalar_tac) (by scalar_tac)) with v hv
  obtain ⟨z,e⟩ := v; simp only at hv; simp
  have cap := hv.scale
  apply spec_bind (UScalar.hcast_inBounds_spec .I64 w (by scalar_tac)); intro i hi
  step as ⟨j,hj⟩
  take_ok (Log.output_ball hv j (by omega)) with b hb
  exact widen_spec (hb.mono (by decide) (by decide)) spread (by omega) ((lip _ _).trans h.mem)

theorem exact_zero (k e t) (p : U64) (run : Exec) :
    inverse_tangent.inverse_tangent k e t ⟨zero,zero⟩ p run = ok (.Ok ⟨zero,zero⟩) ∧
    Holds (arctan 0) ⟨zero,zero⟩ := by
  refine ⟨?_,by rw [arctan_zero]; exact origin_input.toHolds⟩
  have h := length _ zero_bound.mant zero_bound.cap
  cases e : Integer.bit_length zero.mantissa <;> simp [e] at h
  rename_i b; have le : b.val ≤ 30 := h.le (zero_short _)
  simp [inverse_tangent.inverse_tangent,ball.Ball.impl.midpoint,ball.Ball.impl.radius,
    Enclosure.is_zero zero_bound,ball.Ball.new,dyadic.Dyadic.is_negative,negative_eq _ zero_bound.mant,
    value,ball.bounds.upper,dyadic.Dyadic.round,ball.RADIUS_PRECISION,e,le,core.result.Result.Insts.CoreOpsTry.branch]
end Verin.Verified.Atan
