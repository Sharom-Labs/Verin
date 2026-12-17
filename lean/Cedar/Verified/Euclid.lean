module
public import Cedar.Verified.Gcd
public import Cedar.Verified.Divide
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer
namespace Cedar.Verified

theorem gcd_word_loop (a b : Words) (na : normalized a.val) (nb : normalized b.val)
    (lb : b.val.length ≤ 1) (run : cedar_execution.run.Run) (hr : ready (some run)) :
    gcd.gcd_magnitudes_loop run a b ⦃ gcdWords a b ⦄ := by
  by_cases small : a.val.length ≤ 2
  · exact gcd_exit a b na small (by omega) run
  change cedar_execution.run.Run.check run = ok (.Ok ()) at hr
  have ne : b.val.length ≠ a.val.length := by omega
  by_cases empty : b.val = []
  · unfold gcd.gcd_magnitudes_loop
    rw [loop.eq_1]
    simp [gcd.gcd_magnitudes_loop.body,alloc.vec.Vec.is_empty,empty,gcdWords,na,show mag [] = 0 by rfl]
  have size : b.val.length = 1 := by have := List.length_pos_iff.mpr empty; omega
  have pos : 0 < mag b.val := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (mag_lower nb (by omega))
  have div := divide_short a.deref b.deref (by simpa [alloc.vec.Vec.deref] using na)
    (by simpa [alloc.vec.Vec.deref] using nb) (by simpa [alloc.vec.Vec.deref] using pos)
    (Or.inr (by simpa [alloc.vec.Vec.deref] using size)) (some run)
  simp [alloc.vec.Vec.deref] at div
  have body : gcd.gcd_magnitudes_loop.body run a b ⦃ out => ∃ r : Words,
      out = .cont (b,r) ∧ normalized r.val ∧ r.val.length ≤ 1 ∧
      Nat.gcd (mag b.val) (mag r.val) = Nat.gcd (mag a.val) (mag b.val) ⦄ := by
    simp [gcd.gcd_magnitudes_loop.body,alloc.vec.Vec.is_empty,empty,small,ne,hr,
      core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_bind div
    rintro _ ⟨q,r,rfl,_,nr,lt,e⟩
    have bound := mag_bound b.val
    rw [size] at bound
    have g : Nat.gcd (mag b.val) (mag r.val) = Nat.gcd (mag a.val) (mag b.val) := by
      rw [← e,Nat.gcd_comm _ (mag b.val),Nat.add_comm,Nat.gcd_add_mul_right_right]
    simp [nr,length_bound nr (lt.trans bound),g]
  unfold gcd.gcd_magnitudes_loop
  rw [loop.eq_1]
  apply spec_bind body
  rintro _ ⟨r,rfl,nr,lr,g⟩
  have next := gcd_exit b r nb (by omega) (by omega) run
  unfold gcd.gcd_magnitudes_loop gcdWords at next
  unfold gcdWords
  simpa only [g] using next

theorem gcd_ordered_word (a b : Words) (na : normalized a.val) (nb : normalized b.val)
    (le : mag b.val ≤ mag a.val) (one : min (mag a.val) (mag b.val) < 2^64)
    (run : cedar_execution.run.Run) (hr : ready (some run)) :
    gcd.gcd_magnitudes_loop run a b ⦃ gcdWords a b ⦄ := by
  apply gcd_word_loop a b na nb _ run hr
  exact length_bound nb (show mag b.val < weight 1 by unfold weight; omega)

theorem gcd_mixed_words (a b : Words) (na : normalized a.val) (nb : normalized b.val)
    (one : min (mag a.val) (mag b.val) < 2^64)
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
    simpa [ho,magnitude.is_less,swap] using gcd_ordered_word b a nb na lt.le (by omega) run hr
  · have ne : o ≠ .lt := by rw [ho,Ne,compare_lt_iff_lt]; exact lt
    have no : magnitude.is_less o = ok false := by cases o <;> simp_all [magnitude.is_less]
    simpa [no] using gcd_ordered_word a b na nb (by omega) one run hr

/-- For unequal sizes this covers an arbitrarily long Euclidean reduction
    followed by the binary base case. The argument order is unrestricted. -/
@[step] theorem gcd_mixed_spec (a b : Integer) (ha : valid a) (hb : valid b)
    (sa : limbs a < Usize.max) (sb : limbs b < Usize.max)
    (one : min (value a).natAbs (value b).natAbs < 2^64)
    (run : cedar_execution.run.Run) (hr : ready (some run)) :
    gcd.Integer.gcd a b run ⦃ correctGcd a b ⦄ := by
  have ax := unpack_size a ha sa
  have bx := unpack_size b hb sb
  rcases a with ⟨x | ⟨an,av⟩⟩ <;> rcases b with ⟨y | ⟨bn,bv⟩⟩
  · exact gcd_two_spec _ _ ha hb (by simp [limbs]; split <;> omega) (by simp [limbs]; split <;> omega) run
  all_goals
    simp only [gcd.Integer.gcd]
    apply spec_bind ax
    rintro v ⟨nv,_,ev⟩
    apply spec_bind bx
    rintro w ⟨nw,_,ew⟩
    apply spec_bind (gcd_mixed_words v w nv nw (by rwa [ev,ew]) run hr)
    rintro _ ⟨d,rfl,nd,ed⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_bind (pack false d nd)
    rintro z ⟨hz,ez⟩
    simp only [spec_ok]
    exact ⟨z,rfl,hz,by rw [ez,ed,ev,ew]; rfl⟩

def threeWords : Integer := ⟨.Big true (.from [1#u64,0#u64,1#u64] (by simp; scalar_tac))⟩

example (run : cedar_execution.run.Run) (hr : ready (some run)) :
    gcd.Integer.gcd ⟨.Small 5#i64⟩ threeWords run ⦃ correctGcd ⟨.Small 5#i64⟩ threeWords ⦄ :=
  gcd_mixed_spec ⟨.Small 5#i64⟩ threeWords trivial (by simp [threeWords,valid,normalized,mag,low])
    (by simp [limbs]; scalar_tac) (by simp [limbs,threeWords]; scalar_tac)
    (by simp [value,threeWords,mag,low]) run hr

end Cedar.Verified
