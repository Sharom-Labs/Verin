module
public import Cedar.Verified.Poly.GcdReturn
public import Cedar.Verified.RatSum

/-! Returning rational operations: no global readiness or workspace assumptions. -/
public section
open Aeneas Std Result WP cedar_arithmetic integer rational
namespace Cedar.Verified.Returned

private theorem commonOk (a b : Integer) (ha : valid a) (hb : valid b) (bp : 0 < value b)
    (run : cedar_execution.run.Run) {g : Integer} (h : gcd.Integer.gcd a b run = ok (.Ok g)) :
    valid g ∧ value g = Int.gcd (value a) (value b) ∧ 0 < value g ∧ value g ∣ value a ∧ value g ∣ value b := by
  obtain ⟨ng,eg⟩ := gcdOk a b ha hb run h
  have := Int.gcd_pos_of_ne_zero_right (value a) bp.ne'
  exact ⟨ng,eg,by omega,by rw [eg]; exact Int.gcd_dvd_left _ _,by rw [eg]; exact Int.gcd_dvd_right _ _⟩

private theorem passed {α β E : Type} {x : Result (core.result.Result α E)}
    {k : core.result.Result α E → Result (core.result.Result β E)} {z : β}
    (h : Std.bind x k = ok (.Ok z)) (err : ∀ e, k (.Err e) ≠ ok (.Ok z)) :
    ∃ a, x = ok (.Ok a) ∧ k (.Ok a) = ok (.Ok z) := by
  obtain ⟨r,hr,h⟩ := splitBind h
  cases r with
  | Err e => exact (err e h).elim
  | Ok a => exact ⟨a,hr,h⟩

set_option maxHeartbeats 1500000 in
theorem qProductHolds (run : cedar_execution.run.Run) : Poly.Multivariate.qProductPartial run := by
  intro x y z hx hy ret
  simp [Rational.multiply,Rational.is_zero,zero_eq _ hx.num,zero_eq _ hy.num,
    is_integer_eq x hx,is_integer_eq y hy,rat_zero,core.result.Result.Insts.CoreOpsTry.branch] at ret
  split at ret
  · rename_i eq; rw [hx.zero_iff.mpr eq,zero_mul]; simp at ret; subst z; exact zero_normal
  split at ret
  · rename_i eq; rw [hy.zero_iff.mpr eq,mul_zero]; simp at ret; subst z; exact zero_normal
  rw [← ite_and] at ret
  split at ret
  · rename_i both; obtain ⟨dx,dy⟩ := both
    obtain ⟨n,stepEq,ret⟩ := passed ret (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    obtain ⟨hn,en⟩ := zProductHolds run _ _ n hx.num hy.num stepEq
    simp [Rational.from_integer,Integer.ONE,Integer.small] at ret
    subst z
    have e : ratValue x * ratValue y = value n := by simp [ratValue,dx,dy,en]
    rw [e]; exact from_integer_normal n hn
  obtain ⟨g,stepEq,ret⟩ := passed ret (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨hg,eg,gp,da,dd⟩ := commonOk _ _ hx.num hy.den hy.pos run stepEq
  simp at ret
  obtain ⟨h,stepEq,ret⟩ := passed ret (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨hh,eh,hp,dc,db⟩ := commonOk _ _ hy.num hx.den hx.pos run stepEq
  simp at ret
  obtain ⟨i,stepEq,ret⟩ := passed ret (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨hi,ei⟩ := exactOk _ _ hx.num hg gp.ne' da run stepEq
  simp at ret
  obtain ⟨j,stepEq,ret⟩ := passed ret (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨hj,ej⟩ := exactOk _ _ hy.num hh hp.ne' dc run stepEq
  simp at ret
  obtain ⟨n,stepEq,ret⟩ := passed ret (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨hn,en⟩ := zProductHolds run _ _ n hi hj stepEq
  simp at ret
  obtain ⟨k,stepEq,ret⟩ := passed ret (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨hk,ek⟩ := exactOk _ _ hx.den hh hp.ne' db run stepEq
  simp at ret
  obtain ⟨l,stepEq,ret⟩ := passed ret (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨hl,el⟩ := exactOk _ _ hy.den hg gp.ne' dd run stepEq
  simp at ret
  obtain ⟨d,stepEq,ret⟩ := passed ret (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨hd,ed⟩ := zProductHolds run _ _ d hk hl stepEq
  simp at ret
  obtain ⟨p,c,e⟩ := cross_cancel hx.cop hy.cop hx.pos hy.pos gp hp eg eh ei ej ek el
  subst z
  refine ⟨⟨hn,hd,?_,?_⟩,?_⟩
  · change 0 < value d; rwa [ed]
  · rw [en,ed]; exact c
  · unfold ratValue; rw [en,ed]; exact e

set_option maxHeartbeats 1500000 in
theorem qSumHolds (run : cedar_execution.run.Run) : Poly.Multivariate.qSumPartial run := by
  intro x y z hx hy ret
  simp [Rational.add,is_integer_eq x hx,is_integer_eq y hy,core.result.Result.Insts.CoreOpsTry.branch] at ret
  rw [← ite_and] at ret
  split at ret
  · rename_i both; obtain ⟨dx,dy⟩ := both
    obtain ⟨n,stepEq,ret⟩ := splitBind ret
    obtain ⟨hn,en⟩ := zSumHolds _ _ n hx.num hy.num stepEq
    simp [Rational.from_integer,Integer.ONE,Integer.small] at ret
    subst z
    have e : ratValue x + ratValue y = value n := by simp [ratValue,dx,dy,en]
    rw [e]; exact from_integer_normal n hn
  obtain ⟨g,stepEq,ret⟩ := passed ret (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨hg,eg,gp,db,dd⟩ := commonOk _ _ hx.den hy.den hy.pos run stepEq
  simp [Integer.ONE,Integer.small,one_eq _ hg] at ret
  split at ret
  · rename_i one
    obtain ⟨u,stepEq,ret⟩ := passed ret (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    obtain ⟨hu,eu⟩ := zProductHolds run _ _ u hx.num hy.den stepEq
    simp at ret
    obtain ⟨v,stepEq,ret⟩ := passed ret (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    obtain ⟨hv,ev⟩ := zProductHolds run _ _ v hy.num hx.den stepEq
    simp at ret
    obtain ⟨n,stepEq,ret⟩ := splitBind ret
    obtain ⟨hn,en⟩ := zSumHolds u v n hu hv stepEq
    obtain ⟨d,stepEq,ret⟩ := passed ret (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    obtain ⟨hd,ed⟩ := zProductHolds run _ _ d hx.den hy.den stepEq
    simp at ret
    rw [eu,ev] at en
    obtain ⟨p,c,e⟩ := sum_cancel (g := 1) (h := 1) (i := value x.denominator) (j := value y.denominator)
      (n := value n) (m := value y.denominator) hx.cop hy.cop hx.pos hy.pos (by decide) (by decide)
      (by omega) (by simp) (mul_one _) (mul_one _) en (mul_one _) (mul_one _)
    subst z
    refine ⟨⟨hn,hd,?_,?_⟩,?_⟩
    · change 0 < value d; rwa [ed]
    · rw [ed]; exact c
    · unfold ratValue; rw [ed]; exact e
  obtain ⟨i,stepEq,ret⟩ := passed ret (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨hi,ei⟩ := exactOk _ _ hx.den hg gp.ne' db run stepEq
  simp at ret
  obtain ⟨j,stepEq,ret⟩ := passed ret (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨hj,ej⟩ := exactOk _ _ hy.den hg gp.ne' dd run stepEq
  simp at ret
  obtain ⟨u,stepEq,ret⟩ := passed ret (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨hu,eu⟩ := zProductHolds run _ _ u hx.num hj stepEq
  simp at ret
  obtain ⟨v,stepEq,ret⟩ := passed ret (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨hv,ev⟩ := zProductHolds run _ _ v hy.num hi stepEq
  simp at ret
  obtain ⟨s,stepEq,ret⟩ := splitBind ret
  obtain ⟨hs,es⟩ := zSumHolds u v s hu hv stepEq
  rw [eu,ev] at es
  simp [zero_eq s hs,rat_zero] at ret
  split at ret
  · rename_i zero
    have eq : ratValue x + ratValue y = 0 := by
      unfold ratValue
      rw [← sum_fraction gp ei ej es hx.pos hy.pos,zero]; simp
    rw [eq]; simp at ret; subst z; exact zero_normal
  obtain ⟨h,stepEq,ret⟩ := passed ret (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨hh,eh,hp,ds,dg⟩ := commonOk s g hs hg gp run stepEq
  simp at ret
  obtain ⟨n,stepEq,ret⟩ := passed ret (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨hn,en⟩ := exactOk _ _ hs hh hp.ne' ds run stepEq
  simp at ret
  obtain ⟨m,stepEq,ret⟩ := passed ret (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨hm,em⟩ := exactOk _ _ hy.den hh hp.ne' (dvd_trans dg dd) run stepEq
  simp at ret
  obtain ⟨d,stepEq,ret⟩ := passed ret (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨hd,ed⟩ := zProductHolds run _ _ d hi hm stepEq
  simp at ret
  obtain ⟨p,c,e⟩ := sum_cancel hx.cop hy.cop hx.pos hy.pos gp hp eg eh ei ej es en em
  subst z
  refine ⟨⟨hn,hd,?_,?_⟩,?_⟩
  · change 0 < value d; rwa [ed]
  · rw [ed]; exact c
  · unfold ratValue; rw [ed]; exact e

theorem qDifferenceHolds (run : cedar_execution.run.Run) : Poly.Multivariate.qDifferencePartial run := by
  intro x y z hx hy ret
  unfold Rational.subtract at ret
  obtain ⟨v,hv,ret⟩ := splitBind ret
  obtain ⟨⟨nv,ev⟩,_⟩ := post (rational_negate_spec y hy) hv
  simpa only [ev,sub_eq_add_neg] using qSumHolds run x v z hx nv ret

theorem qDivideOk (x y z : Rational) (hx : Normal x) (hy : Normal y) (nz : ratValue y ≠ 0)
    (run : cedar_execution.run.Run) (ret : Rational.divide x y run = ok (.Ok z)) :
    Normal z ∧ ratValue z = ratValue x / ratValue y := by
  unfold Rational.divide at ret
  obtain ⟨r,hr,ret⟩ := splitBind ret
  obtain ⟨v,rfl,⟨nv,ev⟩,_⟩ := post (reciprocal_spec y hy nz) hr
  simp [core.result.Result.Insts.CoreOpsTry.branch] at ret
  obtain ⟨r,hr,ret⟩ := splitBind ret
  cases r with
  | Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      error.ArithmeticError.Insts.CoreConvertFromInterrupt.from] at ret
  | Ok u =>
    simp at ret; subst z
    simpa only [ev,div_eq_mul_inv] using qProductHolds run x v u hx nv hr

end Cedar.Verified.Returned

namespace Cedar.Verified.Poly.Multivariate
open Returned

theorem qAdd (n : Nat) (o : Order) (a b : QS) (run : Exec) : qAddSpec n o a b run :=
  qAddOfSum n o a b run (qSumHolds run)

theorem qSubtract (n : Nat) (o : Order) (a b : QS) (run : Exec) : qSubtractSpec n o a b run :=
  qSubtractOfDifference n o a b run (qDifferenceHolds run)

theorem qScale (n : Nat) (o : Order) (a : QS) (m : M) (c : Q) (run : Exec) : qScaleSpec n o a m c run :=
  qScaleOfProduct n o a m c run (qProductHolds run)

theorem qMultiply (n : Nat) (o : Order) (a b : QS) (run : Exec) : qMultiplySpec n o a b run :=
  qMultiplyOfSumProduct n o a b run (qSumHolds run) (qProductHolds run)

end Cedar.Verified.Poly.Multivariate
