module
public import Cedar.Verified.Binary
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer
namespace Cedar.Verified

@[step] theorem two_words (a : View) (size : a.val.length ≤ 2) :
    magnitude.to_u128 a ⦃ r => ∃ x, r = some x ∧ x.val = mag a.val ⦄ := by
  unfold magnitude.to_u128
  simp only [Slice.len_val]
  rcases (show a.val.length = 0 ∨ a.val.length = 1 ∨ a.val.length = 2 by omega) with h|h|h
  · simp [mag,h,low]
  · simp [h]
    step as ⟨x,hx⟩
    step as ⟨y,hy⟩
    exact ⟨y,rfl,by rw [mag_one h]; scalar_tac⟩
  · simp [h]
    step as ⟨x,hx⟩
    step as ⟨y,hy⟩
    step as ⟨s,hs⟩
    step as ⟨w,hw⟩
    step as ⟨v,hv⟩
    step as ⟨t,ht⟩
    refine ⟨t,rfl,?_⟩
    have se : s.val = x.val <<< 64 := by
      rw [hs,show y.val = x.val by scalar_tac,Nat.mod_eq_of_lt]; rw [Nat.shiftLeft_eq]; scalar_tac
    clear hs
    have or : (s ||| v).val = s.val ||| v.val := by
      change (s.bv ||| v.bv).toNat = _; rw [BitVec.toNat_or]; rfl
    rw [ht,or,se,show v.val = w.val by scalar_tac,← Nat.shiftLeft_add_eq_or_of_lt
      (show w.val < 2^64 by scalar_tac),Nat.shiftLeft_eq]
    rw [Nat.add_comm]; simp [mag,h,low,hx,hw]

def gcdWords (a b : Words) (r : core.result.Result Words cedar_execution.interrupt.Interrupt) :=
  ∃ v, r = .Ok v ∧ normalized v.val ∧ mag v.val = Nat.gcd (mag a.val) (mag b.val)

theorem gcd_exit (a b : Words) (na : normalized a.val) (la : a.val.length ≤ 2)
    (lb : b.val.length ≤ 2) (run : cedar_execution.run.Run) :
    gcd.gcd_magnitudes_loop run a b ⦃ gcdWords a b ⦄ := by
  unfold gcd.gcd_magnitudes_loop
  rw [loop.eq_1]
  have small : a.len ≤ 2#usize := by scalar_tac
  simp [gcd.gcd_magnitudes_loop.body,alloc.vec.Vec.is_empty,small]
  split
  · rename_i h
    simp [gcdWords,na,h,show mag [] = 0 by rfl]
  · have ax : a.deref.val.length ≤ 2 := by simpa [alloc.vec.Vec.deref] using la
    have bx : b.deref.val.length ≤ 2 := by simpa [alloc.vec.Vec.deref] using lb
    step as ⟨o,x,ho,hx⟩
    subst o
    step as ⟨u,hu⟩
    apply spec_bind (two_words b.deref (by simpa [alloc.vec.Vec.deref] using lb))
    rintro _ ⟨y,rfl,hy⟩
    step as ⟨v,hv⟩
    apply spec_bind (binary_spec u v)
    intro g hg
    apply spec_bind (wide_limbs g)
    rintro z ⟨nz,ez⟩
    simp [alloc.vec.Vec.deref] at hx hy
    simp [gcdWords,nz,ez,hg,hu,hv,core.option.Option.unwrap_or,hx,hy]

theorem gcd_words (a b : Words) (na : normalized a.val) (nb : normalized b.val)
    (la : a.val.length ≤ 2) (lb : b.val.length ≤ 2) (run : cedar_execution.run.Run) :
    gcd.gcd_magnitudes a b run ⦃ gcdWords a b ⦄ := by
  unfold gcd.gcd_magnitudes
  dsimp only
  apply spec_bind (magnitude_compare_spec a.deref b.deref
    (by simpa [alloc.vec.Vec.deref] using na) (by simpa [alloc.vec.Vec.deref] using nb))
  intro o _
  have swap : gcdWords b a = gcdWords a b := by funext r; simp [gcdWords,Nat.gcd_comm (mag b.val)]
  cases o
  · simpa [magnitude.is_less,swap] using gcd_exit b a nb lb la run
  all_goals simpa [magnitude.is_less] using gcd_exit a b na la lb run

def correctGcd (a b : Integer) (r : core.result.Result Integer cedar_execution.interrupt.Interrupt) :=
  ∃ z, r = .Ok z ∧ valid z ∧ value z = Int.gcd (value a) (value b)

/-- The public gcd for signed inputs up to two words, including gcd(0,0). -/
@[step] theorem gcd_two_spec (a b : Integer) (ha : valid a) (hb : valid b)
    (sa : limbs a ≤ 2) (sb : limbs b ≤ 2) (run : cedar_execution.run.Run) :
    gcd.Integer.gcd a b run ⦃ correctGcd a b ⦄ := by
  have ax := unpack_size a ha (by scalar_tac)
  have bx := unpack_size b hb (by scalar_tac)
  rcases a with ⟨x | ⟨an,av⟩⟩ <;> rcases b with ⟨y | ⟨bn,bv⟩⟩ <;> simp only [gcd.Integer.gcd]
  · apply spec_bind (abs64 x)
    intro u hu
    step as ⟨m,hm⟩
    apply spec_bind (abs64 y)
    intro v hv
    step as ⟨n,hn⟩
    apply spec_bind (binary_spec m n)
    intro d hd
    rw [show m.val = u.val by scalar_tac,show n.val = v.val by scalar_tac] at hd
    have bound : d.val < 2^64 := by
      rw [hd]; by_cases h : u.val = 0
      · rw [h,Nat.gcd_zero_left]; scalar_tac
      have := Nat.gcd_le_left v.val (Nat.pos_of_ne_zero h); scalar_tac
    apply spec_bind (UScalar.hcast_inBounds_spec .I128 d (by scalar_tac))
    intro k hk
    apply spec_bind (from_i128_spec k)
    rintro z ⟨hz,ez⟩
    simp only [spec_ok]
    refine ⟨z,rfl,hz,?_⟩
    rw [ez,hk,hd,hu,hv]; rfl
  all_goals
    apply spec_bind ax
    rintro v ⟨nv,lv,ev⟩
    apply spec_bind bx
    rintro w ⟨nw,lw,ew⟩
    apply spec_bind (gcd_words v w nv nw (by omega) (by omega) run)
    rintro _ ⟨d,rfl,nd,ed⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_bind (pack false d nd)
    rintro z ⟨hz,ez⟩
    simp only [spec_ok]
    exact ⟨z,rfl,hz,by rw [ez,ed,ev,ew]; rfl⟩

example (run : cedar_execution.run.Run) : gcd.Integer.gcd big ⟨.Small (-6)#i64⟩ run
    ⦃ correctGcd big ⟨.Small (-6)#i64⟩ ⦄ :=
  gcd_two_spec big ⟨.Small (-6)#i64⟩ big_valid trivial (by simp [limbs,big]) (by simp [limbs]) run

example : gcd.binary_gcd 48#u128 18#u128 ⦃ z => z.val = 6 ⦄ := binary_spec _ _

end Cedar.Verified
