module
public import Cedar.Verified.Capacity
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer
namespace Cedar.Verified

def reduction (A B : Nat) (x y : Words) := normalized x.val ∧ normalized y.val ∧
  mag y.val ≤ mag x.val ∧ mag x.val ≤ A ∧ mag y.val < B ∧
  Nat.gcd (mag x.val) (mag y.val) = Nat.gcd A B

theorem pack_copy (a : View) (v : Words) (nv : normalized v.val)
    (e : low a.val 0 + mag v.val * weight 0 = low a.val a.len.val) :
    Integer.from_sign_magnitude false v ⦃ x => valid x ∧ value x = mag a.val ∧ limbs x ≤ a.val.length ⦄ := by
  have eq : mag v.val = mag a.val := by simpa [weight,low,mag] using e
  apply spec_mono (pack false v nv)
  rintro x ⟨hx,ex⟩
  simp [eq] at ex
  exact ⟨hx,ex,limbs_le hx (by rw [ex]; exact mag_bound _)⟩

theorem lehmer_finish (a b : View) (x y : Integer) (hx : valid x) (hy : valid y)
    (cap : workspace a.val.length) (le : 0 ≤ value y ∧ value y ≤ value x)
    (sx : value x ≤ mag a.val) (sy : value y < mag b.val)
    (g : Int.gcd (value x) (value y) = Nat.gcd (mag a.val) (mag b.val)) :
    (do let u ← Integer.into_magnitude x
        let v ← Integer.into_magnitude y
        let o ← magnitude.compare u.deref v.deref
        let l ← magnitude.is_less o
        if l then ok (some (v,u)) else ok (some (u,v)))
      ⦃ p => ∃ u v, p = some (u,v) ∧ reduction (mag a.val) (mag b.val) u v ⦄ := by
  have size := cap.1
  have bound := mag_bound a.val
  apply spec_bind (move_words x hx (has_room (Nat.lt_of_le_of_lt (limbs_le hx
    (show (value x).natAbs < weight a.val.length by omega)) (by omega))))
  rintro u ⟨nu,_,eu⟩
  apply spec_bind (move_words y hy (has_room (Nat.lt_of_le_of_lt (limbs_le hy
    (show (value y).natAbs < weight a.val.length by omega)) (by omega))))
  rintro v ⟨nv,_,ev⟩
  apply spec_bind (magnitude_compare_spec u.deref v.deref
    (by simpa [alloc.vec.Vec.deref] using nu) (by simpa [alloc.vec.Vec.deref] using nv))
  intro o ho
  simp [alloc.vec.Vec.deref] at ho
  have ne : o ≠ .lt := by rw [ho,Ne,compare_lt_iff_lt]; omega
  have no : magnitude.is_less o = ok false := by cases o <;> simp_all [magnitude.is_less]
  rw [no]; simp [reduction,nu,nv,eu,ev]; unfold Int.gcd at g; exact ⟨by omega,by omega,by omega,g⟩

theorem read_prefix {α : Type} {k : I128 → Result α} {post : Post α}
    (a : View) (s : U64) (small : mag a.val / 2^s.val < 2^63)
    (next : ∀ x : I128, x.val = (mag a.val / 2^s.val : Nat) → k x ⦃ post ⦄) :
    (do let v ← magnitude.shift_right a s
        let o ← magnitude.to_u128 v.deref
        let t ← lift (core.option.Option.unwrap_or o 0#u128)
        let x ← lift (UScalar.hcast .I128 t)
        k x) ⦃ post ⦄ := by
  have h := spec_bind (leading_prefix a s small) next
  simp only [Std.bind_assoc] at h
  exact h

set_option maxHeartbeats 700000 in
theorem lehmer_step (a b : View) (na : normalized a.val) (large : 2 < a.val.length)
    (cap : workspace a.val.length) (len : b.val.length = a.val.length)
    (pos : 0 < mag b.val) (le : mag b.val ≤ mag a.val) :
    gcd.lehmer_step a b ⦃ p => p = none ∨ ∃ u v, p = some (u,v) ∧ reduction (mag a.val) (mag b.val) u v ⦄ := by
  unfold gcd.lehmer_step
  apply spec_bind (bits_bound a na large cap)
  rintro n ⟨hn,bound⟩
  step as ⟨s,hs⟩
  have small : mag a.val / 2^s.val < 2^63 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,show 63+s.val = n.val by omega]; exact bound
  have order := Nat.div_le_div_right (c := 2^s.val) le
  apply (read_prefix a s small)
  intro x ex
  apply (read_prefix b s (order.trans_lt small))
  intro y ey
  let S := 2^s.val
  have tails : Lehmer.Tails (mag a.val) (mag b.val) S (mag a.val % S) (mag b.val % S) := by
    have p : 0 < S := Nat.two_pow_pos _
    have := Nat.mod_lt (mag a.val) p; have := Nat.mod_lt (mag b.val) p
    constructor <;> omega
  have init (m : Nat) (i : I128) (eq : i.val = (m / 2^s.val : Nat)) :
      (m : Int) = i.val * S + (m%S : Nat) := by
    rw [eq,← Int.natCast_mul,← Int.natCast_add]; exact congrArg Int.ofNat (Nat.div_add_mod' _ _).symm
  apply spec_bind (Lehmer.matrix_loop _ _ _ _ _ x y tails (by rw [ex]; exact_mod_cast small) (by rw [ex,ey]; exact ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr order⟩)
    (init _ _ ex) (init _ _ ey))
  rintro ⟨f,g,h,k⟩ ⟨i,j,state⟩
  simp only at state
  simp
  split
  · simp
  · have nz : g.val ≠ 0 := by scalar_tac
    obtain ⟨sf,sg,sh,sk,_⟩ := Lehmer.bounded state
    apply spec_bind (copy_spec a 0#usize a.len (by scalar_tac) (by scalar_tac))
    rintro v ⟨nv,_,ev⟩
    apply spec_bind (pack_copy a v nv ev)
    rintro m ⟨hm,em,lm⟩
    apply spec_bind (copy_spec b 0#usize b.len (by scalar_tac) (by scalar_tac))
    rintro w ⟨nw,_,ew⟩
    apply spec_bind (pack_copy b w nw ew)
    rintro t ⟨ht,et,lt⟩
    apply spec_bind (combine m t hm ht (cap.down lm) (cap.down (by omega)) f g sf sg)
    rintro u ⟨hu,eu⟩
    apply spec_bind (combine m t hm ht (cap.down lm) (cap.down (by omega)) h k sh sk)
    rintro z ⟨hz,ez⟩
    rw [em,et] at eu ez
    have desc := state.desc
    apply spec_mono (lehmer_finish a b u z hu hz cap (by omega) (by omega) (by omega)
      (by rw [eu,ez]; exact state.gcd))
    exact fun _ p => Or.inr p

end Cedar.Verified
