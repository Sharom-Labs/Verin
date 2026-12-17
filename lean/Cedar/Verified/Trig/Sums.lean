module
public import Cedar.Verified.Trig.Taylor
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Trig
open Enclosure Exp Real

open trigonometric

structure Sums (x : ℝ) (n w k : Nat) (s c : S) : Prop where
  ss : Sized n s
  sc : Sized n c
  sine : |(difference s:ℝ)-2^w*(polynomial x k).im| ≤ ↑(2*(k/2):Nat)
  cosine : |(difference c:ℝ)-2^w*(polynomial x k).re| ≤ ↑(2*((k+1)/2):Nat)

theorem accumulate_error {a b v : ℤ} {w j : Nat} {t u : ℝ}
    (h : |(a:ℝ)-2^w*t| ≤ j) (e : b = a+v) (f : |(v:ℝ)-2^w*u| ≤ 2) :
    |(b:ℝ)-2^w*(t+u)| ≤ ↑(j+2:Nat) := by
  rw [e,Int.cast_add,mul_add,add_sub_add_comm,Nat.cast_add,Nat.cast_ofNat]
  exact (abs_add_le _ _).trans (add_le_add h f)

theorem add_spec {x n w s c} (k : U64) (h : Sums x n w k.val s c) (a : M) (l : count a = n)
    (neg : Bool) (hn : neg = decide (x < 0)) (ha : |(number a:ℝ)-2^w*(|x|^k.val/k.val.factorial)| ≤ 2) :
    add_term s c a k neg ⦃ p => p.1 = .Ok () → Sums x n w (k.val+1) p.2.1 p.2.2 ⦄ := by
  unfold add_term; step as ⟨i,hi⟩; step as ⟨j,hj⟩; step as ⟨t,ht⟩
  have dj : decide (j = 1#u64) = decide (k.val/2%2=1) := by scalar_tac
  split
  · have odd : k.val%2=1 := by scalar_tac
    apply spec_bind (Exp.accumulate s a _ h.ss l); rintro ⟨r,v⟩ hv
    apply (spec_ok _).mpr; intro ok; obtain ⟨lv,ev⟩ := hv ok; simp only at lv ev
    refine ⟨lv,h.sc,?_,?_⟩
    · simp only [poly_next,odd,ite_true,Complex.add_im,Complex.mul_I_im,Complex.ofReal_re]
      rw [show 2*((k.val+1)/2) = 2*(k.val/2)+2 by omega]
      exact accumulate_error h.sine ev (flip_sign ha (by simp [odd,dj,hn]))
    · simpa [poly_next,odd,show (k.val+1+1)/2 = (k.val+1)/2 by omega] using h.cosine
  · have even : k.val%2≠1 := by scalar_tac
    apply spec_bind (Exp.accumulate c a _ h.sc l); rintro ⟨r,v⟩ hv
    apply (spec_ok _).mpr; intro ok; obtain ⟨lv,ev⟩ := hv ok; simp only at lv ev
    refine ⟨h.ss,lv,?_,?_⟩
    · simpa [poly_next,even,show (k.val+1)/2 = k.val/2 by omega] using h.sine
    · simp only [poly_next,ite_eq_right even,Complex.add_re,Complex.ofReal_re]
      rw [show 2*((k.val+1+1)/2) = 2*((k.val+1)/2)+2 by omega]
      exact accumulate_error h.cosine ev (flip_sign ha (by simp [even,dj]))

structure Power (x : ℝ) (n w k : Nat) (a : M) : Prop where
  size : count a = n
  pos : 0 < k
  first : k = 1 → number a = 2^w
  close : |(number a:ℝ)-2^w*(|x|^(k-1)/(k-1).factorial)| ≤ 2

theorem advance {x n w k a} (h : Power x n w k a) (hx : |x| ≤ 1) {q : M}
    (e : (number q:ℝ)/2^w = |x|) {d : M} (ld : count d = n) (ed : number d = number a*number q/2^w/k) :
    Power x n w (k+1) d := by
  have pos := h.pos
  refine ⟨ld,by omega,by omega,?_⟩
  have first : k-1 = 0 → |x| ≤ 1/2 ∨ (number a:ℝ) = 2^w := by
    intro z; right; exact_mod_cast h.first (by omega)
  simpa [Nat.sub_add_cancel pos] using term_step_general hx first h.close e (b := number d)
    (by rw [Nat.sub_add_cancel pos,ed])
end Cedar.Verified.Trig
