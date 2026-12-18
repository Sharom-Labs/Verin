module
public import Verin.Verified.Poly.Product
@[expose] public section
open Aeneas Std Result WP Polynomial verin_polynomials.univariate
namespace Verin.Verified.Poly

theorem zEvaluate (x : ZP) (a : Z) {n m : Nat} (hx : Fits (ZB n) x.coefficients.val) (ha : ZB m a)
    (cap : workspace (rowCost m n x.coefficients.val.length)) (run : Exec) (hr : ready (some run)) :
    integer.evaluation.IntegerPolynomial.evaluate x a run
      ⦃ success (fun y => valid y ∧ value y = (zVal x).eval (value a)) ⦄ := by
  have check : verin_arithmetic.verin_execution.run.Run.check run = ok (.Ok ()) := hr
  simp [integer.evaluation.IntegerPolynomial.evaluate,verin_arithmetic.integer.Integer.ZERO,verin_arithmetic.integer.Integer.small]
  unfold integer.evaluation.IntegerPolynomial.evaluate_loop
  let l := x.coefficients.val.length
  apply loop.spec_decr_nat (fun (_,i) => i.val) (fun (y,i) => i.val ≤ l ∧ ZB (rowCost m n (l-i.val)) y ∧
    value y * value a ^ i.val + (part value x.coefficients.val i.val).eval (value a) = (zVal x).eval (value a))
  · rintro ⟨y,i⟩ ⟨le,h,e⟩
    simp only [integer.evaluation.IntegerPolynomial.evaluate_loop.body]
    split
    · step as ⟨j,hj⟩
      have eq : i.val = j.val+1 := by omega
      have lt : j.val < x.coefficients.val.length := by change j.val < l; omega
      have cost : rowCost m n (l-j.val) = rowCost m n (l-i.val)+m+n+1 := by
        rw [show l-j.val = l-i.val+1 by omega,rowNext]; omega
      have room := cap.down (rowMono m n (show l-j.val ≤ l by omega))
      rw [cost] at room
      simp [check,core.result.Result.Insts.CoreOpsTry.branch]
      apply spec_bind (zTimes h ha run hr (room.down (by omega)))
      rintro _ ⟨p,rfl,hp,ep⟩
      simp
      step as ⟨c,hc⟩; subst c
      apply spec_bind (zPlus hp (hx _ lt) room)
      rintro z ⟨hz,ez⟩
      simp only [spec_ok]
      refine ⟨by omega,by rw [cost]; exact hz,?_,by omega⟩
      rw [ez,ep,← e,eq,part,pow_succ]; simp [atD,lt]; ring
    · have eq : i.val = 0 := by scalar_tac
      simp only [spec_ok]; exact ⟨y,rfl,h.1,by simpa [eq,part] using e⟩
  · exact ⟨le_rfl,zNil _,by simp [value,zVal,dense]⟩

theorem qEvaluate (x : QP) (a : Q) {n m : Nat} (hx : Fits (QB n) x.coefficients.val) (ha : QB m a)
    (cap : workspace (rowCost m n x.coefficients.val.length)) (run : Exec) (hr : ready (some run)) :
    rational.arithmetic.RationalPolynomial.evaluate x a run
      ⦃ success (fun y => Normal y ∧ ratValue y = (qVal x).eval (ratValue a)) ⦄ := by
  have check : verin_arithmetic.verin_execution.run.Run.check run = ok (.Ok ()) := hr
  simp [rational.arithmetic.RationalPolynomial.evaluate,rat_zero]
  unfold rational.arithmetic.RationalPolynomial.evaluate_loop
  let l := x.coefficients.val.length
  apply loop.spec_decr_nat (fun (_,i) => i.val) (fun (y,i) => i.val ≤ l ∧ QB (rowCost m n (l-i.val)) y ∧
    ratValue y * ratValue a ^ i.val + (part ratValue x.coefficients.val i.val).eval (ratValue a) = (qVal x).eval (ratValue a))
  · rintro ⟨y,i⟩ ⟨le,h,e⟩
    simp only [rational.arithmetic.RationalPolynomial.evaluate_loop.body]
    split
    · step as ⟨j,hj⟩
      have eq : i.val = j.val+1 := by omega
      have lt : j.val < x.coefficients.val.length := by change j.val < l; omega
      have cost : rowCost m n (l-j.val) = rowCost m n (l-i.val)+m+n+1 := by
        rw [show l-j.val = l-i.val+1 by omega,rowNext]; omega
      have room := cap.down (rowMono m n (show l-j.val ≤ l by omega))
      rw [cost] at room
      simp [check,core.result.Result.Insts.CoreOpsTry.branch]
      apply spec_bind (qTimes h ha run hr (room.down (by omega)))
      rintro _ ⟨p,rfl,hp,ep⟩
      simp
      step as ⟨c,hc⟩; subst c
      apply spec_bind (qPlus hp (hx _ lt) run hr room)
      rintro _ ⟨z,rfl,hz,ez⟩
      simp
      refine ⟨by omega,by rw [cost]; exact hz,?_,by omega⟩
      rw [ez,ep,← e,eq,part,pow_succ]; simp [atD,lt]; ring
    · have eq : i.val = 0 := by scalar_tac
      simp only [spec_ok]; exact ⟨y,rfl,h.1,by simpa [eq,part] using e⟩
  · exact ⟨le_rfl,qNil (by simp [rowCost]),by simp [zero_normal.2,qVal,dense]⟩

end Verin.Verified.Poly
