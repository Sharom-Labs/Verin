module
public import Verin.Verified.Poly.Eliminate
@[expose] public section
open Aeneas Std Result WP Polynomial verin_polynomials.univariate
namespace Verin.Verified.Poly

theorem scaleClear (r s : List Z) (j : Nat) (a : ℤ) (lt : j < s.length) (lt' : j < r.length)
    (high : ∀ i, j+1 ≤ i → (dense value r).coeff i = 0)
    (e : dense value s = dense value r + (C a-1)*part value r j) :
    dense value (s.set j z0) = C a * dense value r - C (a*value r[j]) * X^j := by
  have split := (truncateAt high).symm
  rw [part,show atD value r j = value r[j] by simp [atD,lt']] at split
  have top : (dense value s).coeff j = value r[j] := by
    rw [e,coeff_add,sub_mul,coeff_sub,coeff_C_mul,one_mul,part_coeff,inside _ _ _ lt']; simp
  rw [writeAt _ _ _ _ lt,top,e,split,show value z0 = 0 by rfl,zero_sub,map_neg,map_mul]; ring

set_option maxHeartbeats 900000 in
theorem zPseudoStep (r q : Buf Z) (i : Usize) (b : ZP) (y : Z) (run : Exec) (hr : ready (some run))
    {k m d : Nat} {t : ℤ[X]} (fr : Fits (ZB k) r.val) (fq : Fits (ZB k) q.val) (fb : Fits (ZB m) b.coefficients.val)
    (hy : ZB m y) (ey : value y = (zVal b).coeff d)
    (lb : b.coefficients.val.length = d+1) (lr : i.val+d < r.val.length) (lq : i.val < q.val.length)
    (cap : workspace (budget k m)) (h : Stage (zVal b) t d (i.val+1) (dense value r.val) (dense value q.val)) :
    integer.division.pseudo_step r q i b y run ⦃ Updated (ZB (budget k m)) value (zVal b) (C (value y)*t) d i.val r q ⦄ := by
  have check : verin_arithmetic.verin_execution.run.Run.check run = ok (.Ok ()) := hr
  simp [integer.division.pseudo_step,check,core.result.Result.Insts.CoreOpsTry.branch,integer_clone]
  step as ⟨l,hl⟩; step as ⟨j,hj⟩
  have el : l.val = d := by scalar_tac
  have ej : j.val = i.val+d := by omega
  have lt : j.val < r.val.length := by omega
  step as ⟨x,hx⟩; subst x
  have room := cap.down (show k+m ≤ budget k m by unfold budget; omega)
  apply spec_bind (scalePrefix q q.len y run hr fq hy room le_rfl)
  rintro ⟨_,v⟩ ⟨rfl,lv,hv,ev⟩
  change v.val.length = q.val.length at lv
  change dense value v.val = dense value q.val + (C (value y)-1)*dense value q.val at ev
  have ev' : dense value v.val = C (value y)*dense value q.val := by rw [ev]; ring
  simp
  step as ⟨old,back,ho,hb⟩; subst old back
  step as ⟨old,back,ho,hb⟩; subst old back
  apply spec_bind (scalePrefix r j y run hr fr hy room (by omega))
  rintro ⟨_,s⟩ ⟨rfl,ls,hs,es⟩
  change s.val.length = r.val.length at ls
  simp [verin_arithmetic.integer.Integer.ZERO,verin_arithmetic.integer.Integer.small]
  step as ⟨old,back,ho,hb⟩; subst old back
  step as ⟨w,hw⟩
  have ew : w.val = s.val.set j.val z0 := by simp [hw]
  have lw : w.val.length = r.val.length := by simp [ew,ls]
  have fw : Fits (ZB (k+m)) w.val := by rw [ew]; exact hs.set _ (zNil _)
  apply spec_bind (zSubRow w i _ b.coefficients.deref l run hr fw (fr _ lt) (m := m)
    (by simpa [alloc.vec.Vec.deref] using fb) (cap.down (by unfold budget; omega))
    (by simp [alloc.vec.Vec.deref,el,lb]) (by omega))
  rintro ⟨_,u⟩ ⟨rfl,lu,hu,eu⟩
  simp [alloc.vec.Vec.deref,el] at eu
  simp [Updated]
  refine ⟨lu.trans lw,lv,hu.mono (fun _ p => zGrow p (by unfold budget; omega)),
    (hv.mono (fun _ p => zGrow p (by unfold budget; omega))).set _ (zGrow (fr _ lt) (by unfold budget; omega)),?_⟩
  rw [writeAt _ _ _ _ (by omega),ev',coeff_C_mul,h.low _ (by omega),mul_zero,sub_zero,eu,ew,
    scaleClear _ _ _ _ (show j.val < s.val.length by omega) lt (fun z hz => h.high _ (by omega)) es]
  have cancel : value r.val[j.val]*(zVal b).coeff d = value y*(dense value r.val).coeff (i.val+d) := by
    rw [← ej,inside _ _ _ lt,ey,mul_comm]
  convert h.next (fun z hz => outside value _ _ (by omega)) (value y) (value r.val[j.val]) cancel using 1 <;> try rfl
  have div : zVal b = part value b.coefficients.val d + C (value y)*X^d := by rw [ey]; exact expansion lb
  rw [div,map_mul,show (X : ℤ[X])^j.val = X^i.val * X^d by rw [ej,pow_add]]; ring_nf; rw [mul_comm (X^i.val)]; rfl

end Verin.Verified.Poly
