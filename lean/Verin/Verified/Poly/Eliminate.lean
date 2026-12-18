module
public import Verin.Verified.Poly.Stage
@[expose] public section
open Aeneas Std Result WP Polynomial verin_polynomials.univariate
namespace Verin.Verified.Poly

theorem zUnitDivision (x y : Z) {k m : Nat} (hx : ZB k x) (hy : ZB m y) (unit : value y = 1 ∨ value y = -1)
    (cap : workspace (budget k m)) (run : Exec) (hr : ready (some run)) :
    verin_arithmetic.integer.arithmetic.Integer.divide_floor x y run
    ⦃ out => ∃ a b, out = .Ok (a,b) ∧ ZB k a ∧ valid b ∧ value b = 0 ∧ value a * value y = value x ⦄ := by
  have := hx.2; have := hy.2; have := cap.1; unfold budget at *
  apply spec_mono (divide_floor_spec x y hx.1 hy.1 (by omega) (by omega) (by omega) run hr)
  rintro _ ⟨a,b,rfl,ha,hb,e,h⟩
  have eb : value b = 0 := by omega
  rw [eb,add_zero] at e
  refine ⟨a,b,rfl,⟨ha,(limbs_mono (y := x) ha ?_).trans hx.2⟩,hb,eb,e⟩
  rw [← e,Int.natAbs_mul]; rcases unit with u | u <;> simp [u]

set_option maxHeartbeats 600000 in
theorem zEliminate (r q : Buf Z) (i : Usize) (b : ZP) (y : Z) (run : Exec) (hr : ready (some run))
    {k m d : Nat} {t : ℤ[X]} (fr : Fits (ZB k) r.val) (fq : Fits (ZB k) q.val) (fb : Fits (ZB m) b.coefficients.val)
    (hy : ZB m y) (ey : value y = (zVal b).coeff d) (unit : value y = 1 ∨ value y = -1)
    (lb : b.coefficients.val.length = d+1) (lr : i.val+d < r.val.length) (lq : i.val < q.val.length)
    (cap : workspace (budget k m)) (h : Stage (zVal b) t d (i.val+1) (dense value r.val) (dense value q.val)) :
    integer.division.eliminate_top r q i b y run ⦃ Updated (ZB (budget k m)) value (zVal b) t d i.val r q ⦄ := by
  have check : verin_arithmetic.verin_execution.run.Run.check run = ok (.Ok ()) := hr
  simp [integer.division.eliminate_top,check,core.result.Result.Insts.CoreOpsTry.branch]
  step as ⟨l,hl⟩; step as ⟨j,hj⟩
  have ej : j.val = i.val+d := by scalar_tac
  have lt : j.val < r.val.length := by omega
  step as ⟨x,hx⟩; subst x
  have top : (dense value r.val).coeff (i.val+d) = value r.val[j.val] := by rw [← ej,inside _ _ _ lt]
  simp [zero_eq _ (fr _ lt).1]
  split
  · rename_i eq; simp only [spec_ok]
    exact ⟨rfl,rfl,rfl,fr.mono (fun _ a => zGrow a (by unfold budget; omega)),
      fq.mono (fun _ a => zGrow a (by unfold budget; omega)),h.skip (top.trans eq)⟩
  apply spec_bind (zUnitDivision _ _ (fr _ lt) hy unit cap run hr)
  rintro _ ⟨a,c,rfl,ha,hc,ec,e⟩
  simp [zero_eq c hc,ec]
  step as ⟨u,hu⟩
  have eu : u.val = b.coefficients.val.length := by scalar_tac
  have row := zSubRow r i a b.coefficients.deref u run hr fr ha (m := m)
    (by simpa [alloc.vec.Vec.deref] using fb) (cap.down (by unfold budget; omega))
    (by simp [alloc.vec.Vec.deref,eu]) (by omega)
  apply spec_bind row
  rintro ⟨_,s⟩ ⟨rfl,ls,hs,es⟩
  simp [alloc.vec.Vec.deref,eu] at es
  simp
  step as ⟨old,back,ho,hb⟩; subst old back
  step as ⟨w,hw⟩
  have ew : w.val = q.val.set i.val a := by simp [hw]
  simp only [Updated,ew,List.length_set]
  refine ⟨trivial,ls,trivial,hs.mono (fun _ h' => zGrow h' (by unfold budget; omega)),
    (fq.set _ ha).mono (fun _ h' => zGrow h' (by unfold budget; omega)),?_⟩
  rw [es,writeAt _ _ _ _ lq,h.low _ (by omega),sub_zero]
  exact h.reduce (fun j hj => outside value _ _ (by omega)) (value a) (by rw [← ey,e,top])

theorem shiftedTop {α R : Type} [CommRing R] (f : α → R) (xs : List α) (a : R) (i d : Nat) :
    (C a * X^i * part f xs d).coeff (i+d) = 0 := by
  rw [mul_right_comm,coeff_mul_X_pow',ite_eq_left (by omega),coeff_C_mul,Nat.add_sub_cancel_left,part_coeff]; simp

set_option maxHeartbeats 600000 in
theorem qEliminate (r q : Buf Q) (i : Usize) (b : QP) (y : Q) (run : Exec) (hr : ready (some run))
    {k m d : Nat} {t : ℚ[X]} (fr : Fits (QB k) r.val) (fq : Fits (QB k) q.val) (fb : Fits (QB m) b.coefficients.val)
    (hy : QB m y) (ey : ratValue y * (qVal b).coeff d = 1)
    (lb : b.coefficients.val.length = d+1) (lr : i.val+d < r.val.length) (lq : i.val < q.val.length)
    (cap : workspace (budget k m)) (h : Stage (qVal b) t d (i.val+1) (dense ratValue r.val) (dense ratValue q.val)) :
    rational.division.eliminate_top r q i b y run ⦃ Updated (QB (budget k m)) ratValue (qVal b) t d i.val r q ⦄ := by
  have check : verin_arithmetic.verin_execution.run.Run.check run = ok (.Ok ()) := hr
  simp [rational.division.eliminate_top,check,core.result.Result.Insts.CoreOpsTry.branch]
  step as ⟨l,hl⟩; step as ⟨j,hj⟩
  have el : l.val = d := by scalar_tac
  have ej : j.val = i.val+d := by omega
  have lt : j.val < r.val.length := by omega
  step as ⟨x,hx⟩; subst x
  have top : (dense ratValue r.val).coeff (i.val+d) = ratValue r.val[j.val] := by rw [← ej,inside _ _ _ lt]
  simp [qzero _ (fr _ lt).1]
  split
  · rename_i eq; simp only [spec_ok]
    exact ⟨rfl,rfl,rfl,fr.mono (fun _ a => qGrow a (by unfold budget; omega)),
      fq.mono (fun _ a => qGrow a (by unfold budget; omega)),h.skip (top.trans eq)⟩
  step as ⟨x,hx⟩; subst x
  apply spec_bind (qTimes (fr _ lt) hy run hr (cap.down (by unfold budget; omega)))
  rintro _ ⟨a,rfl,ha,e⟩
  simp
  have row := qSubRow r i a b.coefficients.deref l run hr fr ha (m := m)
    (by simpa [alloc.vec.Vec.deref] using fb) cap (by simp [alloc.vec.Vec.deref,lb,el]) (by omega)
  apply spec_bind row
  rintro ⟨_,s⟩ ⟨rfl,ls,hs,es⟩
  simp [alloc.vec.Vec.deref,el] at es
  simp [rat_zero]
  step as ⟨old,back,ho,hb⟩; subst old back
  step as ⟨u,hu⟩
  step as ⟨old,back,ho,hb⟩; subst old back
  step as ⟨w,hw⟩
  have eu : u.val = s.val.set j.val q0 := by simp [hu]
  have ew : w.val = q.val.set i.val a := by simp [hw]
  simp only [Updated,eu,ew,List.length_set]
  refine ⟨trivial,ls,trivial,hs.set _ (qNil (by omega)),
    (fq.mono (fun _ h' => qGrow h' (by unfold budget; omega))).set _ (qGrow ha (by unfold budget; omega)),?_⟩
  have cancel : ratValue a * (qVal b).coeff d = (dense ratValue r.val).coeff (i.val+d) := by
    rw [e,mul_assoc,ey,mul_one,top]
  rw [writeAt _ _ _ _ (by simp at ls; omega),writeAt _ _ _ _ lq,h.low _ (by omega),sub_zero,es,ej,
    coeff_sub,shiftedTop,sub_zero,show ratValue q0 = 0 from zero_normal.2]
  have div : qVal b = part ratValue b.coefficients.val d + C ((qVal b).coeff d)*X^d := expansion lb
  convert h.reduce (fun j hj => outside ratValue _ _ (by omega)) (ratValue a) cancel using 1
  rw [div,← cancel,pow_add,zero_sub,map_neg,map_mul]; ring

end Verin.Verified.Poly
