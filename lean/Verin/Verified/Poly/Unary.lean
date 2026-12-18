module
public import Verin.Verified.Poly.RationalSum
@[expose] public section
open Aeneas Std Result WP Polynomial verin_polynomials.univariate
namespace Verin.Verified.Poly

theorem zNeg (x : ZP) (hx : zValid x) : integer.arithmetic.IntegerPolynomial.negate x ⦃ zRep (-zVal x) ⦄ := by
  let xs := x.coefficients
  have loopSpec : integer.arithmetic.IntegerPolynomial.negate_loop xs (alloc.vec.Vec.with_capacity Z xs.len) 0#usize
      ⦃ v => Builds valid value (-zVal x) v.val xs.val.length ⦄ := by
    unfold integer.arithmetic.IntegerPolynomial.negate_loop
    apply loop.spec_decr_nat (fun (_,i) => xs.val.length-i.val) (fun (v,i) =>
      i.val ≤ xs.val.length ∧ Builds valid value (-zVal x) v.val i.val)
    · rintro ⟨v,i⟩ ⟨le,b⟩
      have := b.size
      simp only [integer.arithmetic.IntegerPolynomial.negate_loop.body]
      split
      · have lt : i.val < xs.val.length := by scalar_tac
        step as ⟨a,ha⟩; subst a
        apply spec_bind (negate_spec _ (hx.1 _ lt))
        rintro y ⟨hy,e⟩
        step as ⟨w,hw⟩; step as ⟨j,hj⟩
        refine ⟨by omega,?_,by omega⟩
        rw [hw,hj]; exact b.push hy (by rw [e,coeff_neg, zVal,inside _ _ _ lt])
      · have eq : i.val = xs.val.length := by scalar_tac
        simp only [spec_ok]; rwa [eq] at b
    · exact ⟨Nat.zero_le _,start _ _ _⟩
  unfold integer.arithmetic.IntegerPolynomial.negate; dsimp only
  apply spec_bind loopSpec
  intro v b
  have e := b.finish (by intro i hi; rw [coeff_neg,zVal,outside _ _ _ hi,neg_zero])
  have t := b.trim (by intro pos; rw [coeff_neg,zVal,inside _ _ _ (by change 0 < x.coefficients.val.length at pos; unfold xs; omega)]; exact neg_ne_zero.mpr (hx.2 pos))
  simpa only [e] using zRaw v b.2.1 t

theorem zScale (x : ZP) {n m : Nat} (hx : Fits (ZB n) x.coefficients.val) (tx : trimmed value x.coefficients.val)
    (a : Z) (ha : ZB m a) (cap : workspace (n+m)) (run : Exec) (hr : ready (some run)) :
    integer.arithmetic.IntegerPolynomial.scale x a run ⦃ success (zRep (zVal x * C (value a))) ⦄ := by
  simp [integer.arithmetic.IntegerPolynomial.scale,zero_eq _ ha.1]
  split
  · rename_i h; simp [h]; apply spec_bind zZero; intro y hy; simp only [spec_ok]; exact ⟨y,rfl,hy⟩
  rename_i nz
  let xs := x.coefficients
  unfold integer.arithmetic.IntegerPolynomial.scale_loop
  apply loop.spec_decr_nat (fun (_,i) => xs.val.length-i.val) (fun (v,i) =>
    i.val ≤ xs.val.length ∧ Builds valid value (zVal x * C (value a)) v.val i.val)
  · rintro ⟨v,i⟩ ⟨le,b⟩
    have := b.size
    simp only [integer.arithmetic.IntegerPolynomial.scale_loop.body]
    split
    · have lt : i.val < x.coefficients.val.length := by scalar_tac
      step as ⟨c,hc⟩; subst c
      apply spec_bind (zTimes (hx _ lt) ha run hr cap)
      rintro _ ⟨y,rfl,hy,e⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      unfold xs at *
      step as ⟨w,hw⟩; step as ⟨j,hj⟩
      refine ⟨by omega,?_,by omega⟩
      rw [hw,hj]; exact b.push hy.1 (by rw [e,coeff_mul_C,zVal,inside _ _ _ lt])
    · unfold xs at *
      have eq : i.val = x.coefficients.val.length := by scalar_tac
      rw [eq] at b
      have e := b.finish (by intro k hk; rw [coeff_mul_C,zVal,outside _ _ _ hk,zero_mul])
      have t := b.trim (by intro pos; rw [coeff_mul_C,zVal,inside _ _ _ (by omega)]; exact mul_ne_zero (tx pos) nz)
      apply spec_bind (zRaw v b.2.1 t)
      intro y hy; simp only [spec_ok]; exact ⟨y,rfl,by rwa [e] at hy⟩
  · exact ⟨Nat.zero_le _,start _ _ _⟩

theorem qNeg (x : QP) (hx : qValid x) : rational.arithmetic.RationalPolynomial.negate x ⦃ qRep (-qVal x) ⦄ := by
  let xs := x.coefficients
  have loopSpec : rational.arithmetic.RationalPolynomial.negate_loop xs (alloc.vec.Vec.with_capacity Q xs.len) 0#usize
      ⦃ v => Builds Normal ratValue (-qVal x) v.val xs.val.length ⦄ := by
    unfold rational.arithmetic.RationalPolynomial.negate_loop
    apply loop.spec_decr_nat (fun (_,i) => xs.val.length-i.val) (fun (v,i) =>
      i.val ≤ xs.val.length ∧ Builds Normal ratValue (-qVal x) v.val i.val)
    · rintro ⟨v,i⟩ ⟨le,b⟩
      have := b.size
      simp only [rational.arithmetic.RationalPolynomial.negate_loop.body]
      split
      · have lt : i.val < xs.val.length := by scalar_tac
        step as ⟨a,ha⟩; subst a
        apply spec_bind (rational_negate_spec _ (hx.1 _ lt))
        rintro y ⟨⟨hy,e⟩,_⟩
        step as ⟨w,hw⟩; step as ⟨j,hj⟩
        refine ⟨by omega,?_,by omega⟩
        rw [hw,hj]; exact b.push hy (by rw [e,coeff_neg, qVal,inside _ _ _ lt])
      · have eq : i.val = xs.val.length := by scalar_tac
        simp only [spec_ok]; rwa [eq] at b
    · exact ⟨Nat.zero_le _,start _ _ _⟩
  unfold rational.arithmetic.RationalPolynomial.negate; dsimp only
  apply spec_bind loopSpec
  intro v b
  have e := b.finish (by intro i hi; rw [coeff_neg,qVal,outside _ _ _ hi,neg_zero])
  have t := b.trim (by intro pos; rw [coeff_neg,qVal,inside _ _ _ (by change 0 < x.coefficients.val.length at pos; unfold xs; omega)]; exact neg_ne_zero.mpr (hx.2 pos))
  simpa only [e] using qRaw v b.2.1 t

theorem qScale (x : QP) {n m : Nat} (hx : Fits (QB n) x.coefficients.val) (tx : trimmed ratValue x.coefficients.val)
    (a : Q) (ha : QB m a) (cap : workspace (n+m)) (run : Exec) (hr : ready (some run)) :
    rational.arithmetic.RationalPolynomial.scale x a run ⦃ success (qRep (qVal x * C (ratValue a))) ⦄ := by
  simp [rational.arithmetic.RationalPolynomial.scale,qzero _ ha.1]
  split
  · rename_i h; simp [h]; apply spec_bind qZero; intro y hy; simp only [spec_ok]; exact ⟨y,rfl,hy⟩
  rename_i nz
  let xs := x.coefficients
  unfold rational.arithmetic.RationalPolynomial.scale_loop
  apply loop.spec_decr_nat (fun (_,i) => xs.val.length-i.val) (fun (v,i) =>
    i.val ≤ xs.val.length ∧ Builds Normal ratValue (qVal x * C (ratValue a)) v.val i.val)
  · rintro ⟨v,i⟩ ⟨le,b⟩
    have := b.size
    simp only [rational.arithmetic.RationalPolynomial.scale_loop.body]
    split
    · have lt : i.val < x.coefficients.val.length := by scalar_tac
      step as ⟨c,hc⟩; subst c
      apply spec_bind (qTimes (hx _ lt) ha run hr cap)
      rintro _ ⟨y,rfl,hy,e⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      unfold xs at *
      step as ⟨w,hw⟩; step as ⟨j,hj⟩
      refine ⟨by omega,?_,by omega⟩
      rw [hw,hj]; exact b.push hy.1 (by rw [e,coeff_mul_C,qVal,inside _ _ _ lt])
    · unfold xs at *
      have eq : i.val = x.coefficients.val.length := by scalar_tac
      rw [eq] at b
      have e := b.finish (by intro k hk; rw [coeff_mul_C,qVal,outside _ _ _ hk,zero_mul])
      have t := b.trim (by intro pos; rw [coeff_mul_C,qVal,inside _ _ _ (by omega)]; exact mul_ne_zero (tx pos) nz)
      apply spec_bind (qRaw v b.2.1 t)
      intro y hy; simp only [spec_ok]; exact ⟨y,rfl,by rwa [e] at hy⟩
  · exact ⟨Nat.zero_le _,start _ _ _⟩

end Verin.Verified.Poly
