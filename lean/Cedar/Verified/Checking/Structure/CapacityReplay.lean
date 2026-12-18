module
public import Cedar.Verified.Poly.Degree
public import Cedar.Verified.Poly.Divide
public import Cedar.Verified.Poly.Returned
public import Cedar.Extracted.Checking.Gaussian
import all Cedar.Extracted.Checking.Gaussian

@[expose] public noncomputable section
namespace Cedar.Verified.Checking.Structure
open Aeneas Std Result WP Poly cedar_arithmetic integer
open Cedar.Verified.Returned

/-- The word count is bounded by the reported bit length even without knowing
how many of the top word's bits are set. -/
theorem bit_length_bounds {x : Z} {b : U64} (h : Integer.bit_length x = ok b) :
    limbs x ≤ b.val / 64 + 1 := by
  rcases x with ⟨i | ⟨sign,v⟩⟩
  · simp only [limbs]; split <;> omega
  · simp only [Integer.bit_length, magnitude.bit_length] at h
    simp only [core.slice.Slice.is_empty, bind_ok, Slice.length] at h
    have len : v.deref.val.length = v.val.length := by simp [alloc.vec.Vec.deref, Slice.from_val]

    by_cases e : v.val = []
    · simp [limbs,e]
    · have ve : v.deref.val.length ≠ 0 := by simpa [len] using e
      simp only [ve, decide_false, Bool.false_eq_true, ite_false] at h
      obtain ⟨i,hi,h⟩ := splitBind h
      obtain ⟨top,_,h⟩ := splitBind h
      obtain ⟨n,hn,h⟩ := splitBind h
      obtain ⟨k,hk,h⟩ := splitBind h
      obtain ⟨bits,hbits,h⟩ := splitBind h
      obtain ⟨zeros,_,h⟩ := splitBind h
      obtain ⟨z,_,h⟩ := splitBind h
      obtain ⟨unused,_,h⟩ := splitBind h
      have en : n.val = v.val.length := by
        have fit : v.deref.len.val ≤ Usize.max := by scalar_tac
        have maxle : Usize.max ≤ UScalar.max .U64 := by
          rw [UScalar.max_UScalarTy_U64_eq]
          rw [Usize.max_def, U64.max_def, Usize.numBits_eq]
          rcases System.Platform.numBits_eq with h|h <;> simp [h,U64.numBits_eq]
        have eq := post (UScalar.cast_inBounds_spec .U64 v.deref.len (fit.trans maxle)) hn
        simpa [len] using eq
      have ek := UScalar.sub_equiv n 1#u64
      rw [hk] at ek
      have eb := UScalar.mul_equiv 64#u64 k
      change UScalar.mul 64#u64 k = ok bits at hbits
      rw [hbits] at eb
      have total := UScalar.add_equiv bits unused
      rw [h] at total
      have ek' : n.val = k.val + 1 := ek.2.1
      have eb' : bits.val = 64 * k.val := eb.2.1
      have et' : b.val = bits.val + unused.val := total.2.1
      simp only [limbs]
      omega

open cedar_checking.core.irreducible.capacity

private theorem bounded_loop_sound (xs : Aeneas.Std.Slice Z) (bits : U64) (i : Usize)
    (h : bounded_loop bits xs i = ok true) :
    ∀ j (hj : j < xs.val.length), i.val ≤ j → limbs xs.val[j] ≤ bits.val / 64 + 1 := by
  unfold bounded_loop at h
  refine loopOk (fun k => bounded_loop.body bits xs k)
    (fun k b => b = true → ∀ j (hj : j < xs.val.length), k.val ≤ j →
      limbs xs.val[j] ≤ bits.val / 64 + 1) ?_ ?_ i true h rfl
  · intro k b body rfl j hj hkj
    unfold bounded_loop.body at body
    have live : k < xs.len := by scalar_tac
    simp only [live,ite_true] at body
    obtain ⟨a,ha,body⟩ := splitBind body
    obtain ⟨n,hn,body⟩ := splitBind body
    split at body
    · simp at body
    · obtain ⟨_,_,body⟩ := splitBind body
      simp at body
  · intro k next b body ih eq j hj hkj
    unfold bounded_loop.body at body
    by_cases live : k < xs.len
    · have idx : k.val < xs.val.length := by scalar_tac
      simp only [live,ite_true] at body
      obtain ⟨a,ha,body⟩ := splitBind body
      obtain ⟨n,hn,body⟩ := splitBind body
      by_cases large : bits < n
      · simp [large] at body
      · simp only [large,ite_false] at body
        obtain ⟨s,hs,body⟩ := splitBind body
        have e : s = next := by simpa using body
        subst s
        by_cases eqj : j = k.val
        · subst j
          unfold Aeneas.Std.Slice.index_usize at ha
          rw [Aeneas.Std.Slice.getElem?_Usize_eq,List.getElem?_eq_getElem idx] at ha
          have v : xs.val[k.val] = a := by simpa using ha
          rw [v]
          have small : n.val ≤ bits.val := by scalar_tac
          exact (bit_length_bounds hn).trans (by omega)
        · have step := UScalar.add_equiv k 1#usize
          rw [hs] at step
          exact ih eq j hj (by have v : next.val = k.val + 1 := step.2.1; omega)
    · simp [live] at body

/-- The bounded scan provides both index and coefficient workspace bounds. -/
theorem bounded_sound {f : ZP} {n : Usize} {bits : U64}
    (validF : zValid f) (h : bounded f n bits = ok true) :
    f.coefficients.val.length ≤ n.val ∧ Fits (ZB (bits.val / 64 + 1)) f.coefficients.val := by
  unfold bounded at h
  obtain ⟨xs,hxs,h⟩ := splitBind h
  have eq : xs = f.coefficients.deref := by
    simpa [cedar_polynomials.univariate.integer.IntegerPolynomial.impl.coefficients] using hxs.symm
  subst xs
  by_cases big : n < f.coefficients.deref.len
  · simp [big] at h
  · simp only [big,ite_false] at h
    have len : f.coefficients.deref.val = f.coefficients.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
    have short : f.coefficients.val.length ≤ n.val := by
      have le : f.coefficients.deref.val.length ≤ n.val := by scalar_tac
      simpa [len] using le
    refine ⟨short, fun j hj => ⟨validF.1 j hj, ?_⟩⟩
    have room := bounded_loop_sound _ _ _ h j (by rwa [len]) (by scalar_tac)
    simpa [len] using room

theorem min_usize_max : 4294967295 ≤ Usize.max := by
  rw [Usize.max_def,Usize.numBits_eq]
  rcases System.Platform.numBits_eq with h|h <;> simp [h]

theorem fixed_product_room {a b : ℕ} (hl : a ≤ 33) (hr : b ≤ 33) :
    workspace (rowCost 65 65 a) ∧ a + b + 4096 ≤ Usize.max := by
  have := min_usize_max
  unfold workspace rowCost
  omega

theorem fixed_division_room {a b : ℕ} (ha : a ≤ 33)
    (platform : System.Platform.numBits = 64 ∨ a ≤ 21) :
    workspace (allowance 33 65 (pivots a b)) := by
  have max64 : allowance 33 65 34 < 2^58 := by decide
  have max32 : allowance 33 65 22 + 2 < 4294967295 := by decide
  have le64 : allowance 33 65 (pivots a b) ≤ allowance 33 65 34 :=
    allowance_mono _ _ (show pivots a b ≤ 34 by unfold pivots; omega)
  unfold workspace
  constructor
  · rcases platform with hp|hp
    · rw [Usize.max_def,Usize.numBits_eq,hp]; norm_num; omega
    · have le32 := allowance_mono 33 65 (show pivots a b ≤ 22 by unfold pivots; omega)
      have wide := min_usize_max
      omega
  · omega

end Cedar.Verified.Checking.Structure
