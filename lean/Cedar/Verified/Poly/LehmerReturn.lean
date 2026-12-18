module

public import Cedar.Verified.Poly.SignedDivision

/-! Recover the actual Lehmer bounds from the successful scalar operations.
    In particular `64 * (length - 1) + topBits` can fit even when
    `64 * length` would overflow. Neither that stronger inequality nor an
    extra free limb in a borrowed magnitude is a precondition here. -/
public section
open Aeneas Std Result WP cedar_arithmetic integer
namespace Cedar.Verified.Returned

private theorem bitLengthOk (a : View) (na : normalized a.val) (large : 2 < a.val.length)
    {n : U64} (h : magnitude.bit_length a = ok n) : 63 ≤ n.val ∧ mag a.val < 2^n.val := by
  simp [magnitude.bit_length, core.slice.Slice.is_empty, show a.val ≠ [] by intro e; simp [e] at large] at h
  obtain ⟨i, hi, h⟩ := splitBind h
  have si := UScalar.sub_equiv a.len 1#usize
  rw [hi] at si
  have ie : i.val = a.val.length - 1 := by have := si.2.1; scalar_tac
  obtain ⟨x, hx, h⟩ := splitBind h
  have xv := post (Slice.index_usize_spec a i (by change i.val < a.val.length; omega)) hx
  obtain ⟨m, hm, h⟩ := splitBind h
  have me : m.val = a.val.length := by simp [lift] at hm; subst m; rw [usize64]; rfl
  obtain ⟨j, hj, h⟩ := splitBind h
  have sj := UScalar.sub_equiv m 1#u64
  rw [hj] at sj
  have je : j.val = m.val - 1 := by have := sj.2.1; scalar_tac
  obtain ⟨t, ht, h⟩ := splitBind h
  have st := UScalar.mul_equiv 64#u64 j
  change UScalar.mul 64#u64 j = ok t at ht
  rw [ht] at st
  have te : t.val = 64 * j.val := st.2.1
  have xp : 0 < x.val := by
    simp [normalized] at na
    rw [xv]; specialize na (by omega)
    exact Nat.pos_of_ne_zero (by simpa only [ie] using na)
  obtain ⟨k, hk, h⟩ := splitBind h
  obtain ⟨lt,_,up⟩ := post (leading x xp) hk
  obtain ⟨s, hs, h⟩ := splitBind h
  have sk : s.val = k.val := by simp [lift] at hs; subst s; scalar_tac
  obtain ⟨b, hb, h⟩ := splitBind h
  have sb := UScalar.sub_equiv 64#u64 s
  rw [hb] at sb
  have be : b.val = 64 - s.val := by have := sb.2.1; scalar_tac
  have sn := UScalar.add_equiv t b
  rw [h] at sn
  have ne : n.val = t.val + b.val := sn.2.1
  have small : x.val < 2^b.val := by
    apply (Nat.mul_lt_mul_right (Nat.two_pow_pos k.val)).mp
    rw [← pow_add,show b.val+k.val = 64 by omega]; exact up
  have ib : i.val < a.val.length := by omega
  have e : mag a.val = low a.val i.val + x.val*weight i.val := by
    unfold mag; rw [show a.val.length = i.val+1 by omega,low_succ _ _ ib,← xv]; rfl
  have le : low a.val i.val < weight i.val := low_bound _ _ ib.le
  have mul := Nat.mul_le_mul_right (weight i.val) small
  rw [Nat.succ_mul] at mul
  refine ⟨by omega,?_⟩
  rw [show n.val = b.val+64*i.val by omega,pow_add]
  unfold weight at *; omega

private theorem factorOk (x : View) (a : I128) (small : a.val.natAbs ≤ 2^63) {v : Words}
    (h : (do let i ← magnitude.magnitude_of_i128 a
             let f ← lift (UScalar.cast .U64 i)
             magnitude.multiplication.multiply_limb x f) = ok v) :
    normalized v.val ∧ signed (a < 0#i128) (mag v.val) = (mag x.val : Int)*a.val := by
  obtain ⟨i, hi, h⟩ := splitBind h
  have ei := post (wide_abs a) hi
  obtain ⟨f, hf, h⟩ := splitBind h
  have ef := post (UScalar.cast_inBounds_spec .U64 i (by scalar_tac)) hf
  have spec : normalized v.val ∧ mag v.val = mag x.val * f.val := by
    by_cases z : f = 0#u64
    · simp [magnitude.multiplication.multiply_limb, z] at h
      subst v; simp [z, normalized, mag, low]
    apply post (limb_spec x f _) h
    simp only [magnitude.multiplication.multiply_limb, z, ite_false] at h
    obtain ⟨j, hj, _⟩ := splitBind h
    have e := UScalar.add_equiv x.len 1#usize
    rw [hj] at e
    have := e.2.1
    scalar_tac
  refine ⟨spec.1, ?_⟩
  simp [signed,spec.2,ef,ei]; split
  · rw [abs_of_neg (by omega)]; ring
  · rw [abs_of_nonneg (by omega)]

private theorem combineOk (x y : View) (a b : I128) (sa : a.val.natAbs ≤ 2^63)
    (sb : b.val.natAbs ≤ 2^63) {z : Integer} (h : gcd.combine x a y b = ok z) :
    valid z ∧ value z = Lehmer.row (mag x.val) (mag y.val) a.val b.val := by
  unfold gcd.combine at h
  rw [← Std.bind_assoc,← Std.bind_assoc,Std.bind_assoc (magnitude.magnitude_of_i128 a)] at h
  obtain ⟨u, hu, h⟩ := splitBind h
  obtain ⟨nu, eu⟩ := factorOk x a sa hu
  rw [← Std.bind_assoc,← Std.bind_assoc,Std.bind_assoc (magnitude.magnitude_of_i128 b)] at h
  obtain ⟨v, hv, h⟩ := splitBind h
  obtain ⟨nv, ev⟩ := factorOk y b sb hv
  obtain ⟨hz,ez⟩ := addSignedOk _ _ u.deref v.deref (by simpa [alloc.vec.Vec.deref] using nu)
    (by simpa [alloc.vec.Vec.deref] using nv) h
  simp [alloc.vec.Vec.deref] at ez eu ev
  exact ⟨hz, by rw [ez,eu,ev]; unfold Lehmer.row; ring⟩

private theorem moved (x : Integer) (hx : valid x) :
    Integer.into_magnitude x ⦃ v => normalized v.val ∧ mag v.val = (value x).natAbs ⦄ := by
  rcases x with ⟨i | ⟨b,v⟩⟩
  · exact spec_mono (move_words _ hx trivial) fun _ h => ⟨h.1,h.2.2⟩
  · simp only [Integer.into_magnitude,spec_ok]
    exact ⟨hx.1, by cases b <;> simp [value]⟩

set_option maxHeartbeats 900000 in
theorem lehmerOk (a b : View) (na : normalized a.val) (large : 2 < a.val.length)
    (pos : 0 < mag b.val) (le : mag b.val ≤ mag a.val) {u v : Words}
    (result : gcd.lehmer_step a b = ok (some (u,v))) : reduction (mag a.val) (mag b.val) u v := by
  unfold gcd.lehmer_step at result
  obtain ⟨n, hn, result⟩ := splitBind result
  obtain ⟨hn, bound⟩ := bitLengthOk a na large hn
  obtain ⟨s, hs, result⟩ := splitBind result
  have sub := UScalar.sub_equiv n 63#u64
  rw [hs] at sub
  have es : 63 + s.val = n.val := by have := sub.2.1; scalar_tac
  have small : mag a.val / 2^s.val < 2^63 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, es]; exact bound
  have order := Nat.div_le_div_right (c := 2^s.val) le
  rw [← Std.bind_assoc] at result
  obtain ⟨x, hx, result⟩ := splitBind result
  have ex := post (leading_prefix a s small) hx
  rw [← Std.bind_assoc] at result
  obtain ⟨y, hy, result⟩ := splitBind result
  have ey := post (leading_prefix b s (order.trans_lt small)) hy
  let S := 2^s.val
  have tails : Lehmer.Tails (mag a.val) (mag b.val) S (mag a.val % S) (mag b.val % S) := by
    have p : 0 < S := Nat.two_pow_pos _
    have := Nat.mod_lt (mag a.val) p; have := Nat.mod_lt (mag b.val) p
    constructor <;> omega
  have init (m : Nat) (i : I128) (eq : i.val = (m / 2^s.val : Nat)) :
      (m : Int) = i.val * S + (m%S : Nat) := by
    rw [eq,← Int.natCast_mul,← Int.natCast_add]; exact congrArg Int.ofNat (Nat.div_add_mod' _ _).symm
  obtain ⟨⟨f,g,j,k⟩, hm, result⟩ := splitBind result
  obtain ⟨_,_,state⟩ := post (Lehmer.matrix_loop _ _ _ _ _ x y tails (by rw [ex]; exact_mod_cast small)
    (by rw [ex,ey]; exact ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr order⟩)
    (init _ _ ex) (init _ _ ey)) hm
  simp only at state
  simp only [uncurry] at result
  split at result
  · simp at result
  · have nz : g.val ≠ 0 := by scalar_tac
    obtain ⟨sf,sg,sj,sk,_⟩ := Lehmer.bounded state
    obtain ⟨p, hp, result⟩ := splitBind result
    obtain ⟨q, hq, result⟩ := splitBind result
    obtain ⟨np, ep⟩ := combineOk a b f g sf sg hp
    obtain ⟨nq, eq⟩ := combineOk a b j k sj sk hq
    have desc := state.desc
    have ord : 0 ≤ value q ∧ value q ≤ value p := by omega
    have gp : Int.gcd (value p) (value q) = Nat.gcd (mag a.val) (mag b.val) := by
      rw [ep,eq]; exact state.gcd
    obtain ⟨u', hu, result⟩ := splitBind result
    obtain ⟨v', hv, result⟩ := splitBind result
    obtain ⟨nu,eu⟩ := post (moved _ np) hu
    obtain ⟨nv,ev⟩ := post (moved _ nq) hv
    obtain ⟨o, ho, result⟩ := splitBind result
    have cmp := post (magnitude_compare_spec u'.deref v'.deref
      (by simpa [alloc.vec.Vec.deref] using nu) (by simpa [alloc.vec.Vec.deref] using nv)) ho
    simp [alloc.vec.Vec.deref] at cmp
    have ne : o ≠ .lt := by rw [cmp,Ne,compare_lt_iff_lt]; omega
    have no : magnitude.is_less o = ok false := by cases o <;> simp_all [magnitude.is_less]
    simp [no] at result
    obtain ⟨rfl,rfl⟩ := result
    simp [reduction,nu,nv,eu,ev]; unfold Int.gcd at gp; exact ⟨by omega,by omega,by omega,gp⟩

end Cedar.Verified.Returned
