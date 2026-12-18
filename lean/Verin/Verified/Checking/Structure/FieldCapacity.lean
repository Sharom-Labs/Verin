module
public import Verin.Verified.Checking.Structure.CapacityReplay
public import Verin.Verified.Poly.Residue
import all Verin.Extracted.Checking.Gaussian

@[expose] public section
namespace Verin.Verified.Checking.Structure
open Aeneas Std Result WP Poly Verin.Verified.Returned
open verin_polynomials.univariate.modular verin_polynomials.verin_number_theory.modular
open verin_checking.core.irreducible.field

private def CanonicalSuffix (xs : Aeneas.Std.Slice U64) (p : U64) (i : Usize) : Prop :=
  ∀ j (hj : j < xs.val.length), i.val ≤ j → xs.val[j].val < p.val

private theorem canonical_loop_sound (xs : Aeneas.Std.Slice U64) (p : U64) (i : Usize)
    (h : canonical_loop0 p xs xs.len i = ok true) : CanonicalSuffix xs p i := by
  unfold canonical_loop0 at h
  refine loopOk (fun k => canonical_loop0.body p xs xs.len k) (fun k b => b = true → CanonicalSuffix xs p k)
    ?_ ?_ i true h rfl
  · intro k b body rfl j hj hkj
    unfold canonical_loop0.body at body
    have live : k < xs.len := by scalar_tac
    simp only [live,ite_true] at body
    obtain ⟨c,hc,body⟩ := splitBind body
    split at body
    · simp at body
    · obtain ⟨_,_,body⟩ := splitBind body
      simp at body
  · intro k next b body ih eq j hj hkj
    unfold canonical_loop0.body at body
    by_cases live : k < xs.len
    · have idx : k.val < xs.val.length := by scalar_tac
      simp only [live,ite_true] at body
      obtain ⟨c,hc,body⟩ := splitBind body
      by_cases wide : c ≥ p
      · simp [wide] at body
      · simp only [wide,ite_false] at body
        obtain ⟨s,hs,body⟩ := splitBind body
        have same : s = next := by simpa using body
        subst s
        have add := UScalar.add_equiv k 1#usize
        rw [hs] at add
        have step : next.val = k.val+1 := add.2.1
        by_cases here : j = k.val
        · subst j
          unfold Aeneas.Std.Slice.index_usize at hc
          rw [Aeneas.Std.Slice.getElem?_Usize_eq,List.getElem?_eq_getElem idx] at hc
          have ec : xs.val[k.val] = c := by simpa using hc
          rw [ec]
          exact lt_of_not_ge wide
        · exact ih eq j hj (by omega)
    · simp [live] at body

/-- The modular representation and the product workspace checks depend only
on the supplied coefficients, not on the hint-producing operation. -/
theorem field_canonical_sound {f : MP} {m : M} (h : canonical f m.value = ok true) :
    mRep m (mVal m f) f ∧ f.coefficients.val.length ≤ 65 := by
  unfold canonical verin_checking.verin_polynomials.univariate.modular.ModularPolynomial.impl.coefficients verin_checking.verin_polynomials.univariate.modular.ModularPolynomial.impl.modulus Modulus.impl.value at h
  simp only [bind_ok] at h
  by_cases wrong : f.modulus.value ≠ m.value
  · simp [wrong] at h
  · have same : f.modulus = m := by
      cases m
      cases f with
      | mk fm cs =>
        cases fm
        exact congrArg Modulus.mk (Decidable.not_not.mp wrong)
    let xs := f.coefficients.deref
    have sameList : xs.val = f.coefficients.val := by simp [xs,alloc.vec.Vec.deref,Slice.from_val]
    simp only [bne_iff_ne,wrong,ite_false] at h
    by_cases large : f.coefficients.deref.len > 65#usize
    · rw [ite_eq_left large] at h
      simp at h
    · rw [ite_eq_right large] at h
      have checks : canonical_loop0 m.value xs xs.len 0#usize = ok true ∧
          (∀ pos : 0 < xs.val.length, xs.val[xs.val.length - 1]'(by omega) ≠ 0#u64) := by
        by_cases ne : f.coefficients.deref.len > 0#usize
        · rw [ite_eq_left ne] at h
          obtain ⟨i,hi,h⟩ := splitBind h
          obtain ⟨c,hc,h⟩ := splitBind h
          by_cases z : c = 0#u64
          · simp [z] at h
          · simp only [z,ite_false] at h
            refine ⟨h,fun pos => ?_⟩
            have sub := UScalar.sub_equiv xs.len 1#usize
            rw [hi] at sub
            have ie : i.val = xs.val.length - 1 := by have v := sub.2.1; scalar_tac
            have lt : i.val < xs.val.length := by omega
            unfold Aeneas.Std.Slice.index_usize at hc
            rw [Aeneas.Std.Slice.getElem?_Usize_eq,List.getElem?_eq_getElem lt] at hc
            have ec : xs.val[i.val] = c := by simpa using hc
            simpa [ie] using (show xs.val[i.val] ≠ 0#u64 from ec.symm ▸ z)
        · refine ⟨?_,fun pos => ?_⟩
          · have eq : canonical_loop0 m.value xs xs.len 0#usize =
                canonical_loop1 m.value xs xs.len 0#usize := rfl
            rw [eq]
            rwa [ite_eq_right ne] at h
          · have gt : f.coefficients.deref.len > 0#usize := by
              change 0 < f.coefficients.deref.val.length at pos
              scalar_tac
            exact (ne gt).elim
      have range := canonical_loop_sound xs m.value 0#usize checks.1
      have entries : Fits (reduced m) f.coefficients.val := by
        intro j hj
        simpa only [sameList,reduced,modulus] using range j (by rwa [sameList]) (by scalar_tac)
      refine ⟨⟨same,entries, ?_,rfl⟩,?_⟩
      · intro nz
        have ix : f.coefficients.val.length - 1 < f.coefficients.val.length := by omega
        apply (residue_zero _ _ (entries _ ix)).not.mpr
        simpa only [sameList] using checks.2 (by rwa [sameList])
      · have sz : f.coefficients.deref.val.length ≤ 65 := by scalar_tac
        simpa [show f.coefficients.deref.val = f.coefficients.val from sameList] using sz

theorem field_guard_true {T : Type} {b : Result Bool} {checked : Result (core.result.Result T ErrorP)}
    {out : T} (h : (do let yes ← b
                       if yes then checked else ok (core.result.Result.Err (E := ErrorP) .Undecided)) = ok (.Ok out)) :
    b = ok true ∧ checked = ok (.Ok out) := by
  obtain ⟨yes,hy,h⟩ := splitBind h
  cases yes <;> simp_all

structure ModularProductRoom (a b : MP) : Prop where
  left : a.coefficients.val.length + 65536 ≤ Usize.max
  total : a.coefficients.val.length + b.coefficients.val.length ≤ Usize.max

/-- Small, canonical operands fit in the product kernel on either index width. -/
theorem modular_product_room {a b : MP} (ha : a.coefficients.val.length ≤ 65)
    (hb : b.coefficients.val.length ≤ 65) : ModularProductRoom a b := by
  have := min_usize_max
  exact ⟨by omega,by omega⟩

/-- Guard inversion for the modular inputs checked before equation replay. -/
theorem checked_bezout_inputs {f d a b : MP} {m : M} (same : f.modulus = m) {run : Exec}
    (h : checked_bezout f d a b run = ok (.Ok true)) :
    mRep m (mVal m a) a ∧ mRep m (mVal m b) b ∧ ModularProductRoom f a ∧ ModularProductRoom d b ∧
      verin_checking.core.irreducible.modular_bezout f d a b run = ok (.Ok true) := by
  simp only [checked_bezout,verin_checking.verin_polynomials.univariate.modular.ModularPolynomial.impl.modulus,Modulus.impl.value,bind_ok,same] at h
  obtain ⟨hf,h⟩ := field_guard_true h
  obtain ⟨hd,h⟩ := field_guard_true h
  obtain ⟨ha,h⟩ := field_guard_true h
  obtain ⟨hb,h⟩ := field_guard_true h
  obtain ⟨ra,la⟩ := field_canonical_sound ha
  obtain ⟨rb,lb⟩ := field_canonical_sound hb
  exact ⟨ra,rb,modular_product_room (field_canonical_sound hf).2 la,
    modular_product_room (field_canonical_sound hd).2 lb,h⟩

end Verin.Verified.Checking.Structure
