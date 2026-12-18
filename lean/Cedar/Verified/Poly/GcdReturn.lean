module
public import Cedar.Verified.Poly.LehmerReturn
public import Cedar.Verified.GeneralGcd
public section
open Aeneas Std Result WP cedar_arithmetic integer
namespace Cedar.Verified.Returned

set_option maxHeartbeats 900000 in
private theorem advance (a b : Words) (na : normalized a.val) (nb : normalized b.val)
    (le : mag b.val ≤ mag a.val) (run : cedar_execution.run.Run) {out}
    (body : gcd.gcd_magnitudes_loop.body run a b = ok out) :
    match out with
    | .cont (u,v) => reduction (mag a.val) (mag b.val) u v
    | .done (.Ok z) => normalized z.val ∧ mag z.val = Nat.gcd (mag a.val) (mag b.val)
    | .done (.Err _) => True := by
  by_cases empty : b.val = []
  · simp [gcd.gcd_magnitudes_loop.body,alloc.vec.Vec.is_empty,empty] at body
    subst out; simp [na,empty,show mag [] = 0 by rfl]
  by_cases small : a.val.length ≤ 2
  · have lb := length_bound nb (le.trans_lt (mag_bound a.val))
    have exit := gcd_exit a b na small (lb.trans small) run
    unfold gcd.gcd_magnitudes_loop at exit
    rw [loop.eq_1] at exit
    simp only [body,bind_ok] at exit
    simp [gcd.gcd_magnitudes_loop.body,alloc.vec.Vec.is_empty,empty,small] at body
    obtain ⟨_,_,body⟩ := splitBind body
    obtain ⟨_,_,body⟩ := splitBind body
    obtain ⟨_,_,body⟩ := splitBind body
    obtain ⟨_,_,body⟩ := splitBind body
    obtain ⟨_,_,body⟩ := splitBind body
    obtain ⟨_,_,body⟩ := splitBind body
    cases Result.ok_injective body
    simpa [gcdWords] using exit
  have large := Nat.lt_of_not_ge small
  have pos : 0 < mag b.val := Nat.lt_of_lt_of_le (weight_pos _) (mag_lower nb (List.length_pos_iff.mpr empty))
  simp [gcd.gcd_magnitudes_loop.body,alloc.vec.Vec.is_empty,empty,small] at body
  obtain ⟨r,_,body⟩ := splitBind body
  cases r with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at body
           subst out; trivial
  | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at body
    obtain ⟨⟨u,v,c⟩,h,body⟩ := splitBind body
    have step : (u = a ∧ v = b ∧ c = false) ∨ (reduction (mag a.val) (mag b.val) u v ∧ c = true) := by
      split at h
      · obtain ⟨o,ho,h⟩ := splitBind h
        cases o with
        | none => left; simpa [eq_comm] using h
        | some p =>
          obtain ⟨x,y⟩ := p
          simp at h
          obtain ⟨rfl,rfl,rfl⟩ := h
          right; refine ⟨?_,rfl⟩
          simpa [alloc.vec.Vec.deref] using lehmerOk a.deref b.deref
            (by simpa [alloc.vec.Vec.deref] using na) (by simpa [alloc.vec.Vec.deref] using large)
            (by simpa [alloc.vec.Vec.deref] using pos) (by simpa [alloc.vec.Vec.deref] using le) ho
      · left; simpa [eq_comm] using h
    rcases step with ⟨rfl,rfl,rfl⟩ | ⟨red,rfl⟩
    · simp at body
      obtain ⟨r,hr,body⟩ := splitBind body
      cases r with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at body
        subst out; trivial
      | Ok =>
        obtain ⟨q,r,e,_,nr,lt,eq⟩ := unsignedOk u.deref v.deref
          (by simpa [alloc.vec.Vec.deref] using na) (by simpa [alloc.vec.Vec.deref] using nb)
          (by simpa [alloc.vec.Vec.deref] using pos) (some run) hr
        cases e
        simp at body
        subst out
        simp [alloc.vec.Vec.deref] at lt eq
        refine ⟨nb,nr,lt.le,le,lt,?_⟩
        rw [← eq,Nat.gcd_comm _ (mag v.val),Nat.add_comm,Nat.gcd_add_mul_right_right]
    · simp at body; subst out; exact red

private theorem gcdLoop (run : cedar_execution.run.Run) (a b : Words) (na : normalized a.val)
    (nb : normalized b.val) (le : mag b.val ≤ mag a.val) {z : Words}
    (h : gcd.gcd_magnitudes_loop run a b = ok (.Ok z)) : normalized z.val ∧
    mag z.val = Nat.gcd (mag a.val) (mag b.val) := by
  refine loopOk (fun p : Words × Words => gcd.gcd_magnitudes_loop.body run p.1 p.2)
    (fun p r => r = .Ok z → normalized p.1.val → normalized p.2.val → mag p.2.val ≤ mag p.1.val →
      normalized z.val ∧ mag z.val = Nat.gcd (mag p.1.val) (mag p.2.val)) ?_ ?_ (a,b) _ h rfl na nb le
  · rintro ⟨x,y⟩ _ hd rfl nx ny ord; exact advance x y nx ny ord run hd
  · rintro ⟨x,y⟩ ⟨u,v⟩ _ hc ih rfl nx ny ord
    obtain ⟨nu,nv,l,_,_,eq⟩ := advance x y nx ny ord run hc
    rw [← eq]; exact ih rfl nu nv l

private theorem gcdWordsOk (run : cedar_execution.run.Run) (a b : Words) (na : normalized a.val)
    (nb : normalized b.val) {z : Words} (h : gcd.gcd_magnitudes a b run = ok (.Ok z)) :
    normalized z.val ∧ mag z.val = Nat.gcd (mag a.val) (mag b.val) := by
  unfold gcd.gcd_magnitudes at h
  obtain ⟨o,ho,h⟩ := splitBind h
  have eq := post (magnitude_compare_spec a.deref b.deref
    (by simpa [alloc.vec.Vec.deref] using na) (by simpa [alloc.vec.Vec.deref] using nb)) ho
  simp [alloc.vec.Vec.deref] at eq
  by_cases lt : mag a.val < mag b.val
  · rw [compare_lt_iff_lt.mpr lt] at eq
    simp [eq,magnitude.is_less] at h
    rw [Nat.gcd_comm]; exact gcdLoop run b a nb na lt.le h
  · have ne : o ≠ .lt := by rw [eq,Ne,compare_lt_iff_lt]; exact lt
    have no : magnitude.is_less o = ok false := by cases o <;> simp_all [magnitude.is_less]
    simp [no] at h; exact gcdLoop run a b na nb (by omega) h

private theorem unpacked (x : Integer) (hx : valid x) :
    Integer.magnitude x ⦃ v => normalized v.val ∧ mag v.val = (value x).natAbs ⦄ := by
  rcases x with ⟨i | ⟨b,v⟩⟩
  · exact spec_mono (unpack _ hx trivial) fun _ h => ⟨h.1,h.2.2⟩
  · simp only [Integer.magnitude]
    apply spec_mono (clone_spec v)
    intro w hw; subst w
    exact ⟨hx.1,by cases b <;> simp [value]⟩

theorem gcdOk (a b : Integer) (ha : valid a) (hb : valid b) (run : cedar_execution.run.Run)
    {z : Integer} (h : gcd.Integer.gcd a b run = ok (.Ok z)) :
    valid z ∧ value z = Int.gcd (value a) (value b) := by
  have ax := unpacked a ha
  have bx := unpacked b hb
  rcases a with ⟨x | ⟨an,av⟩⟩ <;> rcases b with ⟨y | ⟨bn,bv⟩⟩
  · obtain ⟨_,e,res⟩ := post (gcd_two_spec _ _ ha hb (by simp [limbs]; split <;> omega)
      (by simp [limbs]; split <;> omega) run) h
    cases e; exact res
  all_goals
    simp only [gcd.Integer.gcd] at h
    obtain ⟨v,hv,h⟩ := splitBind h
    obtain ⟨w,hw,h⟩ := splitBind h
    obtain ⟨nv,ev⟩ := post ax hv
    obtain ⟨nw,ew⟩ := post bx hw
    obtain ⟨r,hr,h⟩ := splitBind h
    cases r with
    | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok d =>
      obtain ⟨nd,ed⟩ := gcdWordsOk run v w nv nw hr
      simp [core.result.Result.Insts.CoreOpsTry.branch] at h
      obtain ⟨_,hz,h⟩ := splitBind h
      simp at h; subst z
      obtain ⟨hz,ez⟩ := post (pack false d nd) hz
      exact ⟨hz,by rw [ez,ed,ev,ew]; rfl⟩

end Cedar.Verified.Returned
