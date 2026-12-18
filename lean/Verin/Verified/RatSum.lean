module
public import Verin.Verified.RatProduct
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer rational
namespace Verin.Verified

set_option maxHeartbeats 1200000 in
@[step] theorem rational_add_spec (x y : Rational) (hx : Normal x) (hy : Normal y)
    (cap : workspace (width x + width y + 1)) (run : verin_execution.run.Run) (hr : ready (some run)) :
    Rational.add x y run ⦃ ratResult (ratValue x + ratValue y) ⦄ := by
  have size := cap.1
  unfold width at size cap
  simp [Rational.add,is_integer_eq x hx,is_integer_eq y hy,core.result.Result.Insts.CoreOpsTry.branch]
  rw [← ite_and]
  split
  · rename_i both; obtain ⟨dx,dy⟩ := both
    apply spec_bind (integer_add_spec _ _ hx.num hy.num (has_room (by omega)) (has_room (by omega)))
    rintro n ⟨hn,en⟩
    simp [Rational.from_integer,Integer.ONE,Integer.small]
    refine ⟨_,rfl,?_⟩
    have e : ratValue x + ratValue y = value n := by simp [ratValue,dx,dy,en]
    rw [e]; exact from_integer_normal n hn
  apply spec_bind (common_factor _ _ hx.den hy.den hy.pos (cap.down (by omega)) (cap.down (by omega)) run hr)
  rintro _ ⟨g,rfl,hg,eg,gp,db,dd,lg⟩
  simp [Integer.ONE,Integer.small,one_eq _ hg]
  split
  · rename_i one
    apply spec_bind (multiply_spec _ _ hx.num hy.den run hr (by omega))
    rintro _ ⟨u,rfl,hu,eu⟩
    simp
    apply spec_bind (multiply_spec _ _ hy.num hx.den run hr (by omega))
    rintro _ ⟨v,rfl,hv,ev⟩
    simp
    have := product_limbs hu eu; have := product_limbs hv ev
    apply spec_bind (integer_add_spec u v hu hv (has_room (by omega)) (has_room (by omega)))
    rintro n ⟨hn,en⟩
    apply spec_bind (multiply_spec _ _ hx.den hy.den run hr (by omega))
    rintro _ ⟨d,rfl,hd,ed⟩
    simp
    rw [eu,ev] at en
    obtain ⟨p,c,e⟩ := sum_cancel (g := 1) (h := 1) (i := value x.denominator) (j := value y.denominator)
      (n := value n) (m := value y.denominator) hx.cop hy.cop hx.pos hy.pos (by decide) (by decide)
      (by omega) (by simp) (mul_one _) (mul_one _) en (mul_one _) (mul_one _)
    refine ⟨_,rfl,⟨hn,hd,?_,?_⟩,?_⟩
    · change 0 < value d; rwa [ed]
    · rw [ed]; exact c
    · unfold ratValue; rw [ed]; exact e
  apply spec_bind (divide_exact_spec _ _ hx.den hg gp.ne' db (by omega) (by omega) run hr)
  rintro _ ⟨i,rfl,hi,ei,li⟩
  simp
  apply spec_bind (divide_exact_spec _ _ hy.den hg gp.ne' dd (by omega) (by omega) run hr)
  rintro _ ⟨j,rfl,hj,ej,lj⟩
  simp
  apply spec_bind (multiply_spec _ _ hx.num hj run hr (by omega))
  rintro _ ⟨u,rfl,hu,eu⟩
  simp
  apply spec_bind (multiply_spec _ _ hy.num hi run hr (by omega))
  rintro _ ⟨v,rfl,hv,ev⟩
  simp
  have := product_limbs hu eu; have := product_limbs hv ev
  apply spec_bind (integer_add_spec u v hu hv (has_room (by omega)) (has_room (by omega)))
  rintro s ⟨hs,es⟩
  have := sum_limbs hs es
  rw [eu,ev] at es
  simp [zero_eq s hs,rat_zero]
  split
  · rename_i zero
    have eq : ratValue x + ratValue y = 0 := by
      unfold ratValue
      rw [← sum_fraction gp ei ej es hx.pos hy.pos,zero]; simp
    rw [eq]; simp only [spec_ok]; exact zero_result
  apply spec_bind (common_factor s g hs hg gp (cap.down (by omega)) (cap.down (by omega)) run hr)
  rintro _ ⟨h,rfl,hh,eh,hp,ds,dg,lh⟩
  simp
  apply spec_bind (divide_exact_spec _ _ hs hh hp.ne' ds (by omega) (by omega) run hr)
  rintro _ ⟨n,rfl,hn,en,_⟩
  simp
  apply spec_bind (divide_exact_spec _ _ hy.den hh hp.ne' (dvd_trans dg dd) (by omega) (by omega) run hr)
  rintro _ ⟨m,rfl,hm,em,lm⟩
  simp
  apply spec_bind (multiply_spec _ _ hi hm run hr (by omega))
  rintro _ ⟨d,rfl,hd,ed⟩
  simp
  obtain ⟨p,c,e⟩ := sum_cancel hx.cop hy.cop hx.pos hy.pos gp hp eg eh ei ej es en em
  refine ⟨_,rfl,⟨hn,hd,?_,?_⟩,?_⟩
  · change 0 < value d; rwa [ed]
  · rw [ed]; exact c
  · unfold ratValue; rw [ed]; exact e

@[step] theorem rational_subtract_spec (x y : Rational) (hx : Normal x) (hy : Normal y)
    (cap : workspace (width x + width y + 1)) (run : verin_execution.run.Run) (hr : ready (some run)) :
    Rational.subtract x y run ⦃ ratResult (ratValue x - ratValue y) ⦄ := by
  unfold Rational.subtract
  apply spec_bind (rational_negate_spec y hy)
  rintro z ⟨⟨hz,ez⟩,sz⟩
  simpa only [ez,sub_eq_add_neg] using rational_add_spec x z hx hz (cap.down (by omega)) run hr

example (run : verin_execution.run.Run) (hr : ready (some run)) :
    Rational.add half half run ⦃ ratResult 1 ⦄ := by
  have h := rational_add_spec _ _ half_normal half_normal half_room run hr
  norm_num [half_value] at h; exact h

example (run : verin_execution.run.Run) (hr : ready (some run)) :
    Rational.subtract half half run ⦃ ratResult 0 ⦄ := by
  simpa using rational_subtract_spec _ _ half_normal half_normal half_room run hr

end Verin.Verified
