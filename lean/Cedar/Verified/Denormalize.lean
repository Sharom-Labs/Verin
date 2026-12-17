module
public import Cedar.Verified.Normalize
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic magnitude
namespace Cedar.Verified

def digitAt (xs : List U64) (i : Nat) := (xs[i]?.getD 0#u64).val

theorem right_digit (a : View) (s : U32) (lt : s.val < 64) (i : Usize) (hi : i.val < a.val.length)
    (x : U64) (hx : x.val = digitAt a.val i.val / 2^s.val) :
    (if s != 0#u32 then do
      let j ← i + 1#usize
      if j < a.len then do
        let y ← Slice.index_usize a j
        let k ← 64#u32 - s
        let z ← y <<< k
        ok (x ||| z)
      else ok x
    else ok x) ⦃ z => z.val * 2^s.val = x.val * 2^s.val + digitAt a.val (i.val+1) % 2^s.val * 2^64 ⦄ := by
  split
  · have p : 0 < s.val := by scalar_tac
    step as ⟨j,hj⟩
    split
    · have inb : j.val < a.val.length := by scalar_tac
      step as ⟨y,hy⟩
      step as ⟨k,hk⟩
      step as ⟨z,hz⟩
      have pow : 2^k.val * 2^s.val = 2^64 := by rw [← pow_add,show k.val+s.val = 64 by omega]
      have small : x.val < 2^k.val := by
        rw [hx,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),pow]; unfold digitAt; scalar_tac
      have comm : (x ||| z).val = (z ||| x).val := by
        change (x.bv ||| z.bv).toNat = (z.bv ||| x.bv).toNat; rw [BitVec.or_comm]
      have next : digitAt a.val (i.val+1) = y.val := by simp [digitAt,← hj,inb,hy]
      rw [comm,merge_bits y x z k.val (by omega) small hz,show 64-k.val = s.val by omega,
        Nat.add_mul,Nat.mul_assoc,pow,next,Nat.add_comm]
    · have out : a.val.length ≤ i.val+1 := by scalar_tac
      simp [digitAt,List.getElem?_eq_none out]
  · have zero : s.val = 0 := by scalar_tac
    simp [zero,Nat.mod_one]

theorem right_bits (a : View) (s : U32) (lt : s.val < 64) (v : Words) (hv : v.val = [])
    (i₀ : Usize) (start : i₀.val ≤ a.val.length) : shift_right_loop a s v i₀
    ⦃ w => mag w.val = mag a.val / (2^s.val * weight i₀.val) ⦄ := by
  let rem := low a.val i₀.val + digitAt a.val i₀.val % 2^s.val * weight i₀.val
  have bound : rem < 2^s.val * weight i₀.val := by
    have h := Nat.mul_le_mul_right (weight i₀.val) (Nat.mod_lt (digitAt a.val i₀.val) (Nat.two_pow_pos s.val))
    rw [Nat.succ_mul] at h
    have b : low a.val i₀.val < weight i₀.val := low_bound _ _ start
    unfold rem; omega
  unfold shift_right_loop
  apply loop.spec_decr_nat (fun (_,i) => a.val.length-i.val) (fun (w,i) =>
    i.val ≤ a.val.length ∧ w.val.length + i₀.val = i.val ∧
    mag w.val * (2^s.val * weight i₀.val) + rem = low a.val i.val + digitAt a.val i.val % 2^s.val * weight i.val)
  · rintro ⟨w,i⟩ ⟨hi,len,e⟩
    simp only [shift_right_loop.body]
    split
    · have inb : i.val < a.val.length := by scalar_tac
      step as ⟨u,hu⟩
      step as ⟨x,hx⟩
      rw [Nat.shiftRight_eq_div_pow] at hx
      apply spec_bind (right_digit a s lt i inb x (by simp [hx,hu,digitAt,inb]))
      intro z hz
      step as ⟨b,hb⟩
      step as ⟨j,hj⟩
      refine ⟨by omega,by simp [hb,hj]; omega,?_,by omega⟩
      have ex : x.val * 2^s.val + digitAt a.val i.val % 2^s.val = u.val := by
        rw [hx,show digitAt a.val i.val = u.val by simp [digitAt,inb,hu],Nat.div_add_mod']
      rw [hb,mag_push,hj,weight_add,low_succ _ _ inb,← hu]
      change (mag w.val + z.val * weight w.val.length) * _ + _ = low a.val i.val + u.val * weight i.val +
        _ * (weight i.val * 2^64)
      calc
        _ = (mag w.val * (2^s.val * weight i₀.val) + rem) + (z.val * 2^s.val) * weight i.val := by rw [← len,weight_add]; ring
        _ = _ := by rw [e,hz,← ex]; ring
    · have eq : i.val = a.val.length := by scalar_tac
      have endz : digitAt a.val i.val = 0 := by simp [digitAt,eq]
      rw [endz,Nat.zero_mod,Nat.zero_mul,Nat.add_zero,eq] at e
      simp only [spec_ok]; unfold mag at *
      rw [← e,Nat.mul_comm _ (2^s.val * weight i₀.val),Nat.mul_add_div (by omega),Nat.div_eq_of_lt bound,Nat.add_zero]
  · simp [start,hv,mag,low,rem]

theorem usize64 (n : Usize) : (UScalar.cast .U64 n).val = n.val := by
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]
  have h := n.hBounds
  change n.val < 2^64
  unfold UScalarTy.numBits at h; rcases System.Platform.numBits_eq with he|he <;> simp [he] at h <;> omega

theorem right_shift (a : View) (s : U64) : shift_right a s
    ⦃ w => normalized w.val ∧ mag w.val = mag a.val / 2^s.val ⦄ := by
  unfold shift_right
  step as ⟨n,hn⟩
  step as ⟨m,hm⟩
  have me : m.val = a.val.length := by rw [hm,usize64]; rfl
  split
  · have le : 64*a.val.length ≤ s.val := by scalar_tac
    have small := (mag_bound a.val).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) le)
    rw [Nat.div_eq_of_lt small]; simp [normalized,mag,low]
  · step as ⟨i,hi⟩
    have iz : i.val = n.val := by
      rw [hi,UScalar.cast_val_eq,Nat.mod_eq_of_lt]
      have h := a.len.hBounds
      change a.val.length < 2^UScalarTy.Usize.numBits at h
      scalar_tac
    step as ⟨j,hj⟩
    step as ⟨k,hk⟩
    have ke : k.val = s.val%64 := by scalar_tac
    step as ⟨l,hl⟩
    apply spec_bind (right_bits a k (by omega) _ (by simp [alloc.vec.Vec.with_capacity]) i (by scalar_tac))
    intro v ev
    unfold weight at ev
    rw [← pow_add,show k.val + 64*i.val = s.val by omega] at ev
    simpa [ev] using trim_all v

theorem denormalize (a : View) (s : U64) (_lt : s.val < 64) : shift_right a s
    ⦃ w => normalized w.val ∧ mag w.val = mag a.val / 2^s.val ⦄ := right_shift a s

example : shift_right (alloc.vec.Vec.deref (alloc.vec.Vec.from [2#u64] (by simp; scalar_tac))) 1#u64
    ⦃ w => mag w.val = 1 ⦄ := by
  apply spec_mono (denormalize _ _ (by scalar_tac))
  rintro w ⟨_,e⟩; rw [e]; simp [alloc.vec.Vec.deref,mag,low]

end Cedar.Verified
