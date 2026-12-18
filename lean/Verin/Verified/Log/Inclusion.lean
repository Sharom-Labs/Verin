module
public import Verin.Verified.Log.Radius
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Log
open Enclosure Exp Real

open dyadic rounding

theorem exact_one {a x} (h : Holds x a) (pos : 0 < real a.midpoint) :
    logarithm.exact_one a ⦃ b => b = true → x = 1 ⦄ := by
  unfold logarithm.exact_one
  apply spec_bind (singleton h); intro b hb; cases b
  · simp
  simp only [ite_true,ball.Ball.impl.midpoint,Enclosure.one_eq,bind_ok]
  apply spec_bind (cmp_pos _ _ h.mid one_bd pos.le (by simp)); intro o ho
  cases o <;> simp
  exact (hb rfl).symm.trans (by simpa using _root_.compare_eq_iff_eq.mp ho.symm)

theorem test_positive {a x} (h : Holds x a) (pos : 0 < real a.midpoint) :
    core.cmp.impls.PartialOrdShared.le dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic a.midpoint a.radius
    ⦃ b => b = false → real a.radius < real a.midpoint ⦄ := by
  change core.cmp.PartialOrd.le.trait_default dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic a.midpoint a.radius ⦃ _ ⦄
  simp only [core.cmp.PartialOrd.le.trait_default,core.cmp.PartialOrd.le.default,core.cmp.PartialOrd.le_body,
    dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic.partial_cmp]
  have t := cmp_pos _ _ h.mid h.rad.bd pos.le h.rad.pos
  cases e : dyadic.Dyadic.Insts.CoreCmpOrd.cmp a.midpoint a.radius <;> simp [e] at t
  simp [t,compare_lt_iff_lt,_root_.le_iff_lt_or_eq]; rintro (lt|eq) ne; exact lt; exact (ne eq.symm).elim

/-- Every successful result for a positive input interval encloses the
    logarithm of every member. The endpoint and division grids are derived. -/
theorem inclusion {cache plan run} (env : Environment cache plan run) (hr : ready (some run))
    {x a} (h : Window (-1048576) 1048576 x a) (pos : real a.radius < real a.midpoint) (p : U64) :
    logarithm.logarithm cache plan a p run ⦃ success (Holds (log x)) ⦄ := by
  have lim := limit_eq; have pm := h.rad.pos.trans_lt pos
  simp only [logarithm.logarithm,ball.Ball.impl.midpoint,ball.Ball.impl.radius,bind_ok]
  apply spec_bind (test_positive h.toHolds pm); intro b _; split
  · simp
  apply spec_bind (exact_one h.toHolds pm); intro z hz; split
  · rename_i eq; rw [hz eq,log_one]; simp only [zero_def,bind_ok,balls.exact]
    apply spec_bind (Enclosure.point zero zero_bound); intro d hd; simp only [zero_val] at hd; simp [hd]
  take_ok (point_spec env hr _ h.mid (h.centre.range pm.ne') pm p) with result ht
  obtain ⟨v,e,w⟩ := result; simp only at ht; simp
  have := ht.scale
  apply spec_bind (UScalar.hcast_inBounds_spec .I64 w (by scalar_tac)); intro i hi
  step as ⟨j,hj⟩
  take_ok (output_ball ht j (by omega)) with centre hc
  simp only [Enclosure.is_zero h.rad.bd,bind_ok,decide_eq_true_eq]; split
  · rename_i eq; have hm := h.mem; unfold contains at hm; rw [eq,abs_nonpos_iff,sub_eq_zero] at hm
    rw [hm]; simp [hc.toHolds]
  rename_i nz
  take_ok (band_sub h.centre h.spread (by omega)) with d hd
  rw [show 30#u64 = rp by apply UScalar.eq_of_val_eq; rw [rp_eq]; rfl]
  take_ok (div_round _ _ h.rad.bd (hd.1.bd (by omega)) rp (by rw [rp_eq]; omega) .TowardPositiveInfinity run hr) with result hs
  obtain ⟨s,o⟩ := result
  exact widen h hc (_root_.lt_of_le_of_ne h.rad.pos (Ne.symm nz)) pos hd.1 hd.2 hs
end Verin.Verified.Log
