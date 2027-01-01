module
public import Verin.Verified.Box.Log
public import Verin.Verified.Trig.Examples
public import Verin.Verified.Log.Examples
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Box
open Enclosure Exp Real

open complex

def originBox : complex.Complex := ⟨⟨zero,zero⟩,⟨zero,zero⟩⟩
def unitBox : complex.Complex := ⟨⟨one,zero⟩,⟨zero,zero⟩⟩

theorem real_axis : originBox.is_real = ok true ∧ unitBox.is_real = ok true := by
  simp [originBox,unitBox,complex.Complex.is_real,ball.Ball.is_exact,ball.Ball.impl.midpoint,
    Enclosure.is_zero zero_bound]

theorem entire_origin (c t s k u v) (p : U64) (run : Exec) :
    exp_box c t s k u v originBox p run = ok (.Ok unitBox) ∧
    compute_sine_and_cosine c t s k u v originBox p run = ok (.Ok (originBox,unitBox)) ∧
    box (Complex.exp 0) unitBox ∧ box (Complex.sin 0) originBox ∧ box (Complex.cos 0) unitBox := by
  have x := (exact_origin c t s run p).1
  have y := (Trig.exact_zero k u v p run).1
  have a : box 1 unitBox := ⟨positive_input.toHolds,origin_input.toHolds⟩
  have b : box 0 originBox := ⟨origin_input.toHolds,origin_input.toHolds⟩
  simp only [exp_box,compute_sine_and_cosine,show originBox.real = ⟨zero,zero⟩ from rfl,x,y,real_axis.1]
  simp [a,b,core.result.Result.Insts.CoreOpsTry.branch,complex.Complex.impl.real,balls.zero,balls.exact,ball.Ball.from_dyadic]
  exact ⟨rfl,rfl,rfl⟩

theorem log_unit (c t k f scale) (p : U64) (run : Exec) :
    log_box c t k f scale unitBox p run = ok (.Ok originBox) ∧ box (Complex.log 1) originBox := by
  refine ⟨?_,by rw [Complex.log_one]; exact ⟨origin_input.toHolds,origin_input.toHolds⟩⟩
  have ha := positive_input.toHolds; have hb := origin_input.toHolds
  have fa : Regular ⟨one,zero⟩ := by simp [Regular,exponentFit,limit_eq]
  have fb : Regular ⟨zero,zero⟩ := by simp [Regular,exponentFit,limit_eq]
  have cmp : ball.Ball.compare ⟨one,zero⟩ ⟨zero,zero⟩ ⦃ o => o = some .gt ⦄ := by
    simp only [ball.Ball.compare,far_zero ha.mid hb.mid (.inr zero_val),far_zero ha.rad.bd hb.rad.bd (.inr zero_val),
      far_zero ha.mid ha.rad.bd (.inr zero_val),far_zero hb.mid hb.rad.bd (.inr zero_val),
      far_zero ha.mid hb.rad.bd (.inr zero_val),far_zero hb.mid ha.rad.bd (.inr zero_val),
      Bool.false_eq_true,ite_false,of_eq,bind_ok]
    apply spec_bind (scaled_neg _ hb.mid.light); rintro t ⟨ht,et,vt⟩
    apply spec_bind (dyadic_sum ha.mid hb.mid fa.1 fb.1 t ht et (by simp [vt])); rintro d ⟨hd,ed⟩
    apply spec_bind (dyadic_sum ha.rad.bd hb.rad.bd fa.2 fb.2 _ hb.rad.bd.light rfl (by simp)); rintro s ⟨hs,es⟩
    rw [vt,widen_real] at ed; rw [widen_real] at es
    apply spec_bind (scaled_neg _ hs.light); rintro n ⟨hn,en,vn⟩
    apply spec_bind (scaled_add _ _ hd.light hn (near hd.exp (by rw [en]; exact hs.exp))); intro u hu
    apply spec_bind (scaled_sign u hu.good); intro i hi
    have pos := hi.2.2.mpr (by rw [hu.eq,vn,ed,es]; norm_num)
    split
    · simp
    · scalar_tac
  cases e : ball.Ball.compare ⟨one,zero⟩ ⟨zero,zero⟩ <;> simp [e] at cmp
  simp [log_box,real_axis.2,balls.zero,balls.exact,ball.Ball.from_dyadic,e,cmp,
    (Log.exact_unit c t p run).1,complex.Complex.impl.real,originBox,show unitBox.real = ⟨one,zero⟩ from rfl,
    core.result.Result.Insts.CoreOpsTry.branch]
end Verin.Verified.Box
