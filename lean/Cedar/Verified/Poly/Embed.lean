module
public import Cedar.Verified.Poly.Construct
@[expose] public section
open Aeneas Std Result WP Polynomial cedar_polynomials.univariate.integer cedar_polynomials.univariate.rational
namespace Cedar.Verified.Poly

variable {α R : Type} [CommRing R] {P : α → Prop} {f : α → R} {p : R[X]} {xs : List α} {n : Nat}

theorem Builds.trim (b : Builds P f p xs n) (last : 0 < n → p.coeff (n-1) ≠ 0) : trimmed f xs := by
  intro pos
  rw [b.2.2 _ _,b.1]; exact last (by rw [← b.1]; exact pos)

theorem Builds.size (b : Builds P f p xs n) : xs.length = n := b.1

theorem zFromInts (xs : Buf I64) : IntegerPolynomial.from_i64s xs
    ⦃ zRep (dense (fun i : I64 => i.val) xs.val) ⦄ := by
  let p := dense (fun i : I64 => i.val) xs.val
  have h : IntegerPolynomial.from_i64s_loop xs (alloc.vec.Vec.with_capacity Z xs.len) 0#usize
      ⦃ v => Builds valid value p v.val xs.val.length ⦄ := by
    unfold IntegerPolynomial.from_i64s_loop
    apply loop.spec_decr_nat (fun (_,i) => xs.val.length-i.val) (fun (v,i) =>
      i.val ≤ xs.val.length ∧ Builds valid value p v.val i.val)
    · rintro ⟨v,i⟩ ⟨le,b⟩
      have len := b.size
      simp only [IntegerPolynomial.from_i64s_loop.body]
      split
      · have lt : i.val < xs.val.length := by scalar_tac
        step as ⟨x,hx⟩
        apply spec_bind (from_i64_spec x)
        rintro z ⟨hz,ez⟩
        step as ⟨w,hw⟩
        step as ⟨j,hj⟩
        refine ⟨by omega,?_,by omega⟩
        rw [hw,hj]; exact b.push hz (by unfold p; rw [inside _ _ _ lt,ez,hx])
      · have eq : i.val = xs.val.length := by scalar_tac
        simp only [spec_ok]; rwa [eq] at b
    · exact ⟨Nat.zero_le _,start _ _ _⟩
  unfold IntegerPolynomial.from_i64s; dsimp only
  apply spec_bind h
  intro v b
  have e := b.finish (fun i hi => outside _ _ i hi)
  simpa only [e] using zNew v b.2.1

theorem embed_loop (xs : Buf Z) (hx : Fits valid xs.val) :
    RationalPolynomial.from_integer_polynomial_loop xs (alloc.vec.Vec.with_capacity Q xs.len) 0#usize
      ⦃ v => Builds Normal ratValue ((dense value xs.val).map (Int.castRingHom ℚ)) v.val xs.val.length ⦄ := by
  unfold RationalPolynomial.from_integer_polynomial_loop
  apply loop.spec_decr_nat (fun (_,i) => xs.val.length-i.val) (fun (v,i) =>
    i.val ≤ xs.val.length ∧ Builds Normal ratValue ((dense value xs.val).map (Int.castRingHom ℚ)) v.val i.val)
  · rintro ⟨v,i⟩ ⟨le,b⟩
    have len := b.size
    simp only [RationalPolynomial.from_integer_polynomial_loop.body]
    split
    · have lt : i.val < xs.val.length := by scalar_tac
      step as ⟨x,he⟩
      simp [integer_clone]
      apply spec_bind (from_integer_spec x (by rw [he]; exact hx _ _))
      rintro z ⟨hz,ez⟩
      step as ⟨w,hw⟩
      step as ⟨j,hj⟩
      refine ⟨by omega,?_,by omega⟩
      rw [hw,hj]; exact b.push hz (by rw [coeff_map,inside _ _ _ lt,ez,he]; rfl)
    · have eq : i.val = xs.val.length := by scalar_tac
      simp only [spec_ok]; rwa [eq] at b
  · exact ⟨Nat.zero_le _,start _ _ _⟩

theorem qEmbed (x : ZP) (hx : zValid x) : RationalPolynomial.from_integer_polynomial x
    ⦃ qRep ((zVal x).map (Int.castRingHom ℚ)) ⦄ := by
  simp [RationalPolynomial.from_integer_polynomial,IntegerPolynomial.impl.coefficients]
  apply spec_bind (embed_loop x.coefficients.deref (by simpa [alloc.vec.Vec.deref] using hx.1))
  intro v b
  simp [alloc.vec.Vec.deref] at b
  simp only [spec_ok]
  refine ⟨⟨b.2.1,b.trim ?_⟩,b.finish ?_⟩
  · intro pos; simp [coeff_map,inside value _ _ (show x.coefficients.val.length-1 < x.coefficients.val.length by omega),hx.2 pos]
  · intro i hi; simp [coeff_map,outside _ _ _ hi]

end Cedar.Verified.Poly
