module
public import Cedar.Verified.Trig.Sums
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Trig
open Enclosure Exp Real

open trigonometric

def Pair (x : ℝ) (w : Nat) (a b : Integer) (e : U64) :=
  Log.Estimate w (sin x) a e ∧ Log.Estimate w (cos x) b e

theorem sums_result {x n w k s c} (h : Sums x n w k s c) (len : n = (w+4)/64+1)
    (tailS : |2^w*(polynomial x k).im - 2^w*sin x| ≤ 1)
    (tailC : |2^w*(polynomial x k).re - 2^w*cos x| ≤ 1)
    {a b : Integer} (ha : valid a) (ea : value a = difference s) (hb : valid b) (eb : value b = difference c)
    {e : U64} (he : e.val = 2*(k/2+1)+1) : Pair x w a b e := by
  have le : weight n ≤ 2^(w+128) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨⟨ha,(sum_size h.ss ea).trans_le le,?_⟩,⟨hb,(sum_size h.sc eb).trans_le le,?_⟩⟩
  · rw [ea]; apply ((abs_sub_le _ _ _).trans (add_le_add h.sine tailS)).trans; exact_mod_cast (show 2*(k/2)+1 ≤ e.val by omega)
  · rw [eb]; apply ((abs_sub_le _ _ _).trans (add_le_add h.cosine tailC)).trans; exact_mod_cast (show 2*((k+1)/2)+1 ≤ e.val by omega)

set_option maxHeartbeats 1800000 in
theorem series_spec (arg a : M) (c : S) (neg : Bool) (w N : U64) (run : Exec) (hr : ready (some run))
    (hw : w.val ≤ limit) (pn : 0 < N.val) (sn : N.val ≤ 2*limit) {x : ℝ} (hx : |x| ≤ 1)
    (len : count arg = (w.val+4)/64+1) (la : count a = count arg) (lc : Sized (count arg) c)
    (ea : number a = 2^w.val) (ec : difference c = number a) (hn : neg = decide (x < 0))
    (eq : (number arg:ℝ)/2^w.val = |x|)
    (tailS : |2^w.val*(polynomial x N.val).im - 2^w.val*sin x| ≤ 1)
    (tailC : |2^w.val*(polynomial x N.val).re - 2^w.val*cos x| ≤ 1) :
    series arg a c neg w N run ⦃ success (fun z => Pair x w.val z.1 z.2.1 z.2.2) ⦄ := by
  have lim := limit_eq; have sp := space
  unfold series series_loop
  apply spec_bind (Exp.width w (by omega)); intro m hm
  apply spec_bind (init m); rintro s ⟨ls,es⟩
  apply loop.spec_decr_nat (fun (_,_,_,_,k) => N.val-k.val) (fun (t,b,d,_,k) =>
    k.val ≤ N.val ∧ Power x (count arg) w.val k.val t ∧ Sums x (count arg) w.val k.val d b)
  · rintro ⟨t,b,d,p,k⟩ ⟨le,ht,hd⟩; simp only [series_loop.body]; split
    · have lt : k.val < N.val := by scalar_tac
      simp only [check_ok run hr,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      apply spec_bind (multiply_shift_spec t arg w p ht.size (by have := ht.size; omega))
      rintro ⟨r,v,f⟩ hv; cases r with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok _ =>
        obtain ⟨lv,ev⟩ := hv rfl; simp only at lv ev; simp
        apply spec_bind (divide_spec v k ht.pos); rintro u ⟨lu,eu⟩
        have l := lu.trans (lv.trans ht.size)
        have next := advance ht hx eq l (by rw [eu,ev])
        apply spec_bind (Trig.add_spec k hd u l neg hn (by simpa using next.close))
        rintro ⟨r,y,z⟩ h; cases r with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | Ok _ =>
          simp; step as ⟨i,hi⟩; rw [hi]; exact ⟨by omega,next,h rfl,by omega⟩
    · have ek : k.val = N.val := by scalar_tac
      rw [ek] at hd
      apply spec_bind (total d hd.ss (by omega)); rintro y ⟨hy,ey,_⟩
      apply spec_bind (total b hd.sc (by omega)); rintro z ⟨hz,ez,_⟩
      step as ⟨i,hi⟩; step as ⟨j,hj⟩; step as ⟨g,hg⟩; step as ⟨e,he⟩
      simp only [success_ok]; exact sums_result hd len tailS tailC hy ey hz ez (by scalar_tac)
  · refine ⟨pn,⟨la,by decide,fun _ => ea,?_⟩,⟨by rw [len,← hm]; exact ls,lc,?_,?_⟩⟩ <;>
      simp [ea,es,ec,polynomial]
end Cedar.Verified.Trig
