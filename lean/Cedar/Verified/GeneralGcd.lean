module
public import Cedar.Verified.Lehmer
public import Cedar.Verified.Euclid
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer
namespace Cedar.Verified

theorem gcd_body (a b : Words) (na : normalized a.val) (nb : normalized b.val)
    (cap : workspace a.val.length) (large : 2 < a.val.length) (nonempty : b.val ≠ [])
    (le : mag b.val ≤ mag a.val) (run : cedar_execution.run.Run) (hr : ready (some run)) :
    gcd.gcd_magnitudes_loop.body run a b ⦃ out => ∃ u v : Words, out = .cont (u,v) ∧
      reduction (mag a.val) (mag b.val) u v ⦄ := by
  have pos : 0 < mag b.val := Nat.lt_of_lt_of_le (weight_pos _) (mag_lower nb (List.length_pos_iff.mpr nonempty))
  have lb := length_bound nb (le.trans_lt (mag_bound a.val))
  have size := cap.1
  have div := divide_vec a b na nb pos (by omega) (by omega) _ hr
  have fallback : magnitude.division.divide a.deref b.deref (some run) ⦃ z =>
      ∃ q r, z = .Ok (q,r) ∧ reduction (mag a.val) (mag b.val) b r ⦄ := by
    apply spec_mono div
    rintro _ ⟨q,r,rfl,_,nr,lt,e⟩
    refine ⟨q,r,rfl,nb,nr,lt.le,le,lt,?_⟩
    rw [← e,Nat.gcd_comm _ (mag b.val),Nat.add_comm,Nat.gcd_add_mul_right_right]
  change cedar_execution.run.Run.check run = ok (.Ok ()) at hr
  simp [gcd.gcd_magnitudes_loop.body,alloc.vec.Vec.is_empty,nonempty,Nat.not_le.mpr large,hr,
    core.result.Result.Insts.CoreOpsTry.branch]
  split
  case isTrue =>
    rename_i eq
    have same : b.val.length = a.val.length := congrArg (fun n : Usize => n.val) eq
    have lm := lehmer_step a.deref b.deref (by simpa [alloc.vec.Vec.deref] using na)
      (by simpa [alloc.vec.Vec.deref] using large) (by simpa [alloc.vec.Vec.deref] using cap)
      (by simpa [alloc.vec.Vec.deref] using same) (by simpa [alloc.vec.Vec.deref] using pos)
      (by simpa [alloc.vec.Vec.deref] using le)
    simp only [Std.bind_assoc]
    apply spec_bind lm
    rintro _ (rfl|⟨u,v,rfl,red⟩)
    · simp
      apply spec_bind fallback
      rintro _ ⟨_,r,rfl,red⟩; simp [red]
    · simp; simpa [alloc.vec.Vec.deref] using red
  · simp
    apply spec_bind fallback
    rintro _ ⟨_,r,rfl,red⟩; simp [red]

theorem gcd_ordered (a b : Words) (na : normalized a.val) (nb : normalized b.val)
    (cap : workspace a.val.length) (le : mag b.val ≤ mag a.val)
    (run : cedar_execution.run.Run) (hr : ready (some run)) :
    gcd.gcd_magnitudes_loop run a b ⦃ gcdWords a b ⦄ := by
  by_cases short : b.val.length ≤ 1
  · exact gcd_word_loop a b na nb short run hr
  by_cases small : a.val.length ≤ 2
  · exact gcd_exit a b na small (Nat.le_trans (length_bound nb (le.trans_lt (mag_bound _))) small) run
  unfold gcd.gcd_magnitudes_loop
  rw [loop.eq_1]
  apply spec_bind (gcd_body a b na nb cap (by omega) (by intro h; simp [h] at short) le run hr)
  rintro _ ⟨u,v,rfl,nu,nv,ord,hi,lt,g⟩
  have next := gcd_ordered u v nu nv (cap.down (length_bound nu (hi.trans_lt (mag_bound _)))) ord run hr
  unfold gcd.gcd_magnitudes_loop gcdWords at next
  unfold gcdWords
  simpa only [g] using next
termination_by mag b.val


theorem gcd_general_words (a b : Words) (na : normalized a.val) (nb : normalized b.val)
    (ca : workspace a.val.length) (cb : workspace b.val.length)
    (run : cedar_execution.run.Run) (hr : ready (some run)) :
    gcd.gcd_magnitudes a b run ⦃ gcdWords a b ⦄ := by
  unfold gcd.gcd_magnitudes
  dsimp only
  apply spec_bind (magnitude_compare_spec a.deref b.deref
    (by simpa [alloc.vec.Vec.deref] using na) (by simpa [alloc.vec.Vec.deref] using nb))
  intro o ho
  simp [alloc.vec.Vec.deref] at ho
  by_cases lt : mag a.val < mag b.val
  · rw [compare_lt_iff_lt.mpr lt] at ho
    have swap : gcdWords b a = gcdWords a b := by funext r; simp [gcdWords,Nat.gcd_comm (mag b.val)]
    simpa [ho,magnitude.is_less,swap] using gcd_ordered b a nb na cb lt.le run hr
  · have ne : o ≠ .lt := by rw [ho,Ne,compare_lt_iff_lt]; exact lt
    have no : magnitude.is_less o = ok false := by cases o <;> simp_all [magnitude.is_less]
    simpa [no] using gcd_ordered a b na nb ca (by omega) run hr

@[step] theorem gcd_spec (a b : Integer) (ha : valid a) (hb : valid b)
    (sa : workspace (limbs a)) (sb : workspace (limbs b))
    (run : cedar_execution.run.Run) (hr : ready (some run)) :
    gcd.Integer.gcd a b run ⦃ correctGcd a b ⦄ := by
  have ax := unpack_size a ha (by have := sa.1; omega)
  have bx := unpack_size b hb (by have := sb.1; omega)
  rcases a with ⟨x | ⟨an,av⟩⟩ <;> rcases b with ⟨y | ⟨bn,bv⟩⟩
  · exact gcd_two_spec _ _ ha hb (by simp [limbs]; split <;> omega) (by simp [limbs]; split <;> omega) run
  all_goals
    simp only [gcd.Integer.gcd]
    apply spec_bind ax
    rintro v ⟨nv,lv,ev⟩
    apply spec_bind bx
    rintro w ⟨nw,lw,ew⟩
    apply spec_bind (gcd_general_words v w nv nw (sa.down lv) (sb.down lw) run hr)
    rintro _ ⟨d,rfl,nd,ed⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_bind (pack false d nd)
    rintro z ⟨hz,ez⟩
    simp only [spec_ok]
    exact ⟨z,rfl,hz,by rw [ez,ed,ev,ew]; rfl⟩

example (run : cedar_execution.run.Run) (hr : ready (some run)) :
    gcd.Integer.gcd threeWords threeWords run ⦃ correctGcd threeWords threeWords ⦄ := by
  have hv : valid threeWords := by simp [threeWords,valid,normalized,mag,low]
  have hw : workspace (limbs threeWords) := by simp [threeWords,limbs,workspace]; scalar_tac
  exact gcd_spec _ _ hv hv hw hw run hr

end Cedar.Verified
