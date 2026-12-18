module

public import Cedar.Verified.Poly.Unsigned
public import Cedar.Verified.Poly.FirstDivision
public import Cedar.Verified.Poly.ProductHolds
public import Cedar.Verified.Exact

/-! Signed floor and exact quotients without a readiness or size premise.
    Only the non-exact opposite-sign branch needs a further limb. -/
public section
open Aeneas Std Result WP cedar_arithmetic integer
namespace Cedar.Verified.Returned

private theorem incOk (q : Words) {m : Words}
    (h : magnitude.addition.add_limb q.deref 1#u64 = ok m) : mag m.val = mag q.val + 1 := by
  apply post (increment q _) h
  unfold magnitude.addition.add_limb at h
  obtain ⟨j, hj, _⟩ := splitBind h
  have e := UScalar.add_equiv q.deref.len 1#usize
  rw [hj] at e
  have := e.2.1
  simp [alloc.vec.Vec.deref] at this
  scalar_tac

set_option maxHeartbeats 1200000 in
theorem floorOk (run : cedar_execution.run.Run) : Poly.Multivariate.zFloorPartial run := by
  intro a b z r ha hb nz h
  have negx := negative a ha
  have negy := negative b hb
  have test := zero_test b hb nz
  rcases a with ⟨x | ⟨an,av⟩⟩ <;> rcases b with ⟨y | ⟨bn,bv⟩⟩
  · obtain ⟨_, _, e, res⟩ := post (divide_small_spec x y nz run) h
    cases e; exact res
  all_goals
    simp only [arithmetic.Integer.divide_floor, test, bind_ok, Bool.false_eq_true, ite_false] at h
    obtain ⟨s, hs, h⟩ := splitBind h
    obtain ⟨t, ht, h⟩ := splitBind h
    obtain ⟨⟨w,_⟩, hw, h⟩ := splitBind h
    simp only [uncurry] at h
    obtain ⟨⟨v,_⟩, hv, h⟩ := splitBind h
    simp only [uncurry] at h
    obtain ⟨res, hd, h⟩ := splitBind h
    obtain ⟨nv, ev⟩ := wordsOk _ ha hv
    obtain ⟨nw, ew⟩ := wordsOk _ hb hw
    simp only at ev ew nv nw
    have es := post negx hs
    have et := post negy ht
    rw [← ev] at es
    rw [← ew] at et
    cases res with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        error.ArithmeticError.Insts.CoreConvertFromInterrupt.from] at h
    | Ok p =>
      obtain ⟨q,u,eq,nq,nu,lt,e⟩ := unsignedOk v w nv nw (by omega) (some run) hd
      cases eq
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      rw [← es, ← et]
      split at h
      · rename_i same
        subst t
        obtain ⟨_, hq, h⟩ := splitBind h
        obtain ⟨_, hu, h⟩ := splitBind h
        simp only [ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨hz, ez⟩ := post (pack false q nq) hq
        obtain ⟨hr, er⟩ := post (pack s u nu) hu
        exact ⟨hz, hr, by rw [ez, er]; exact floor_same _ _ _ _ _ e lt⟩
      · rename_i ne
        simp [alloc.vec.Vec.is_empty] at h
        split at h
        · rename_i empty
          obtain ⟨_, hq, h⟩ := splitBind h
          simp [Integer.ZERO, Integer.small] at h
          obtain ⟨rfl,rfl⟩ := h
          have zero : mag u.val = 0 := by simp [mag, empty, low]
          rw [zero,Nat.add_zero] at e
          rw [zero] at lt
          obtain ⟨hz, ez⟩ := post (pack true q nq) hq
          exact ⟨hz, trivial, by rw [ez]; exact floor_exact _ _ ne _ _ _ e lt⟩
        · rename_i nonempty
          have pos : 0 < mag u.val := Nat.lt_of_lt_of_le (weight_pos _)
            (mag_lower nu (List.length_pos_of_ne_nil nonempty))
          obtain ⟨m, hm, h⟩ := splitBind h
          obtain ⟨d, hd, h⟩ := splitBind h
          obtain ⟨_, hq, h⟩ := splitBind h
          obtain ⟨_, hu, h⟩ := splitBind h
          simp only [ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          have em := incOk q hm
          obtain ⟨nd, ed⟩ := post (sub_any w u.deref (by simpa [alloc.vec.Vec.deref] using nu)
            (by simpa [alloc.vec.Vec.deref] using lt.le)) hd
          obtain ⟨hz, ez⟩ := post (pack_all true m) hq
          obtain ⟨hr, er⟩ := post (pack t d nd) hu
          refine ⟨hz, hr, ?_⟩
          rw [ez, er, em]
          exact floor_adjust _ _ ne _ _ _ _ _ e lt pos (by simpa [alloc.vec.Vec.deref] using ed)

-- Exact coefficient division used in rational cancellation.
set_option maxHeartbeats 800000 in
theorem exactOk (a b : Integer) (ha : valid a) (hb : valid b) (nz : value b ≠ 0)
    (dvd : value b ∣ value a) (run : cedar_execution.run.Run) {z : Integer}
    (h : arithmetic.Integer.divide_exact a b run = ok (.Ok z)) :
    valid z ∧ value z * value b = value a := by
  have negx := negative a ha
  have negy := negative b hb
  have dv := Int.natAbs_dvd_natAbs.mpr dvd
  rcases a with ⟨x | ⟨an,av⟩⟩ <;> rcases b with ⟨y | ⟨bn,bv⟩⟩
  · suffices arithmetic.Integer.divide_exact ⟨.Small x⟩ ⟨.Small y⟩ run
        ⦃ r => ∃ t, r = .Ok t ∧ valid t ∧ value t * y.val = x.val ⦄ by
      obtain ⟨_, e, res⟩ := post this h
      cases e; exact res
    simp only [value] at nz dvd
    simp only [arithmetic.Integer.divide_exact]
    step as ⟨u,hu⟩
    step as ⟨v,hv⟩
    step as ⟨q,hq⟩
    apply spec_bind (from_i128_spec q)
    rintro z ⟨hz,ez⟩
    simp only [spec_ok]
    exact ⟨z,rfl,hz,by rw [ez,hq,show u.val=x.val by scalar_tac,show v.val=y.val by scalar_tac,
      Int.tdiv_mul_cancel dvd]⟩
  all_goals
    simp only [arithmetic.Integer.divide_exact] at h
    obtain ⟨⟨v,_⟩, hv, h⟩ := splitBind h
    simp only [uncurry] at h
    obtain ⟨⟨w,_⟩, hw, h⟩ := splitBind h
    simp only [uncurry] at h
    obtain ⟨res, hd, h⟩ := splitBind h
    obtain ⟨nv, ev⟩ := wordsOk _ ha hv
    obtain ⟨nw, ew⟩ := wordsOk _ hb hw
    simp only at ev ew nv nw
    cases res with
    | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok p =>
      obtain ⟨q,u,eq,nq,_,lt,e⟩ := unsignedOk v w nv nw (by omega) (some run) hd
      cases eq
      rw [← ev, ← ew, ← e] at dv
      have zero := Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right (dvd_mul_left _ _)).mp dv) lt
      rw [zero,Nat.add_zero] at e
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨s, hs, h⟩ := splitBind h
      obtain ⟨t, ht, h⟩ := splitBind h
      obtain ⟨_, hq, h⟩ := splitBind h
      simp only [ok.injEq, core.result.Result.Ok.injEq] at h
      subst h
      obtain ⟨hz,ez⟩ := post (pack (s != t) q nq) hq
      have es := post negx hs
      have et := post negy ht
      rw [← ev] at es
      rw [← ew] at et
      refine ⟨hz, ?_⟩
      change value _ = signed (s != t) (mag q.val) at ez
      rw [ez, ← et, signed_cancel, e, es]

end Cedar.Verified.Returned
