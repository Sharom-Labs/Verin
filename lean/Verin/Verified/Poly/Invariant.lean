module
public import Verin.Verified.Poly.Pseudo
@[expose] public section
open Aeneas Std Result WP Polynomial
namespace Verin.Verified.Poly

variable {α R P : Type} [CommRing R] {B : Nat → α → Prop} {f : α → R} {a b : R[X]} {c : R}
  {n m d l i : Nat} {r q : Vec α}

def DividesWith (V : P → Prop) (v : P → R[X]) (t b : R[X]) (out : P × P) :=
  V out.1 ∧ V out.2 ∧ t = v out.1*b + v out.2 ∧ (v out.2).degree < b.degree

structure Inv (B : Nat → α → Prop) (f : α → R) (a b : R[X]) (c : R) (n m d l i : Nat) (r q : Vec α) : Prop where
  time : i ≤ l
  lr : r.val.length = l+d
  lq : q.val.length = l
  fr : Fits (B (allowance n m (l-i))) r.val
  fq : Fits (B (allowance n m (l-i))) q.val
  stage : Stage b (C c^(l-i)*a) d i (dense f r.val) (dense f q.val)

theorem initial (grow : ∀ x, B n x → B (n+1) x) (z : α) (hz : B (n+1) z) (ez : f z = 0)
    (lr : r.val.length = l+d) (fr : Fits (B n) r.val) (eq : q.val = List.replicate l z) :
    Inv B f (dense f r.val) b c n m d l l r q := by
  refine ⟨le_rfl,lr,by simp [eq],by simpa [allowance] using fr.mono grow,?_,?_⟩
  · rw [eq,Nat.sub_self,allowance]; intro j hj; rw [List.getElem_replicate]; exact hz
  · rw [eq,dense_zero f z ez]; exact ⟨by simp,fun j hj => outside _ _ _ (by omega),by simp⟩

theorem Inv.room (h : Inv B f a b c n m d l (i+1) r q) (cap : workspace (allowance n m l)) :
    workspace (budget (allowance n m (l-(i+1))) m) := by
  have := h.time
  rw [← allowance.eq_2 n m]; exact cap.down (allowance_mono n m (by omega))

theorem Inv.advance (h : Inv B f a b c n m d l (i+1) r q) {u v : Buf α}
    (lu : u.val.length = r.val.length) (lv : v.val.length = q.val.length)
    (fu : Fits (B (budget (allowance n m (l-(i+1))) m)) u.val)
    (fv : Fits (B (budget (allowance n m (l-(i+1))) m)) v.val)
    (s : Stage b (C c * (C c^(l-(i+1))*a)) d i (dense f u.val) (dense f v.val)) :
    Inv B f a b c n m d l i ⟨u⟩ ⟨v⟩ := by
  have := h.time
  refine ⟨by omega,lu.trans h.lr,lv.trans h.lq,?_,?_,?_⟩
  all_goals rw [show l-i = l-(i+1)+1 by omega]
  · exact fu
  · exact fv
  · rw [pow_succ',mul_assoc]; exact s

theorem Inv.finish (h : Inv B f a b c n m d l 0 r q) (db : b.degree = d)
    {V : P → Prop} {v : P → R[X]} {x y : P} (hx : V x ∧ v x = dense f q.val) (hy : V y ∧ v y = dense f r.val) :
    DividesWith V v (C c^l*a) b (x,y) := by
  refine ⟨hx.1,hy.1,?_,?_⟩
  · rw [hx.2,hy.2]; exact h.stage.law
  · rw [hy.2,db,degree_lt_iff_coeff_zero]; exact fun j hj => h.stage.high j (by omega)

end Verin.Verified.Poly
