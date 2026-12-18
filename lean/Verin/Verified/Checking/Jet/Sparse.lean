module
public import Verin.Verified.Checking.Jet.Order
public import Verin.Verified.Checking.Derivative.Terms
import all Verin.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Filter Topology Asymptotics Aeneas Std Result
open verin_checking.core.jet verin_checking.core.gaussian
namespace Verin.Verified.Checking.Jet
open Returned Identity Derivative
variable {α : Type} {s : Scale α} {a b c r : Sparse} {x y : Mono} {run : Poly.Exec} {k l : Usize}

def term (s : Scale α) (x : Mono) : F α :=
  (fun _ => denote x.scalar * s.param ^ x.param.val) * weight s x.degree.val x.logs.val

def val (s : Scale α) : Sparse → F α
  | .End => 0
  | .More x a => term s x + val s a

def good : Sparse → Prop
  | .End => True
  | .More x a => Canonical x.scalar ∧ good a

theorem term_bound (s : Scale α) (x : Mono) :
    term s x =O[s.atPoint] weight s x.degree.val x.logs.val :=
  (isBigO_refl _ _).const_mul_left _

theorem bounded (s : Scale α) (a : Sparse) : Tail s 0 (val s a) := by
  induction a with
  | End => exact Tail.zero ..
  | More x a ih => exact (Tail.relax ⟨_,term_bound s x⟩ (Nat.zero_le _)).add ih

theorem coeff_valid (n : I64) : Canonical (coeff n) := (coeff_ok (fun _ => 0) n).valid

theorem coeff_val (n : I64) : denote (coeff n) = n.val := by
  have h := (coeff_ok (fun _ => 0) n).eq
  simpa [Euler.meaning] using h

theorem cons_ok (s : Scale α) (vx : Canonical x.scalar) (va : good a)
    (h : cons x a = ok (.Ok b)) : good b ∧ val s b = term s x + val s a := by
  simp only [cons,zeroEq x.scalar vx,bind_ok,decide_eq_true_eq] at h
  split at h
  · rename_i hz; simp at h; subst b
    refine ⟨va,?_⟩; ext t; simp [term,hz]
  · simp at h; subst b; exact ⟨⟨vx,va⟩,rfl⟩

theorem insert_ok (s : Scale α) (vx : Canonical x.scalar) (va : good a)
    (h : verin_checking.core.jet.insert x a k run = ok (.Ok b)) :
    good b ∧ val s b = term s x + val s a := by
  induction a generalizing b k with
  | End =>
    rw [verin_checking.core.jet.insert] at h
    split at h
    · simp at h
    exact cons_ok s vx va h
  | More y r ih =>
    rw [verin_checking.core.jet.insert] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch,← ite_and] at h
    split at h
    · simp at h
    split at h
    · rename_i eq
      pair_return z,hz from h
      obtain ⟨vz,ez⟩ := addOk vx va.1 run hz
      obtain ⟨v,e⟩ := cons_ok s vz va.2 h
      refine ⟨v,?_⟩
      rw [e,val]; simp only [term,ez,eq.1,eq.2.1,eq.2.2]; funext t; simp only [Pi.add_apply,Pi.mul_apply]; ring
    obtain ⟨_,_,h⟩ := splitBind h
    pair_return u,hu from h
    obtain ⟨vu,eu⟩ := ih va.2 hu
    simp at h; subst b
    exact ⟨⟨va.1,vu⟩,by simp only [val,eu]; abel⟩

theorem sum_ok (s : Scale α) (va : good a) (vb : good b)
    (h : verin_checking.core.jet.sum a b run = ok (.Ok c)) :
    good c ∧ val s c = val s a + val s b := by
  induction a generalizing b with
  | End => rw [verin_checking.core.jet.sum] at h; simp at h; subst c; exact ⟨vb,by simp [val]⟩
  | More y r ih =>
    rw [verin_checking.core.jet.sum] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    pair_return u,hu from h
    obtain ⟨vu,eu⟩ := insert_ok s va.1 vb hu
    obtain ⟨v,e⟩ := ih va.2 vu h
    exact ⟨v,by rw [e,eu,val]; abel⟩

theorem fits_ok (s : Scale α) (h : fits a k l = ok true) :
    val s a =O[s.atPoint] weight s k.val l.val := by
  induction a with
  | End => exact isBigO_zero ..
  | More x a ih =>
    rw [fits] at h
    split at h
    · simp at h
    split at h
    · split at h
      · simp at h
      exact ((term_bound s x).trans (s.compare (by scalar_tac) (by scalar_tac))).add (ih h)
    have gt : k.val+1 ≤ x.degree.val := by scalar_tac
    exact (Tail.sharp (Tail.relax ⟨_,term_bound s x⟩ gt) _).add (ih h)

theorem remove_ok (s : Scale α) (va : good a) (h : verin_checking.core.jet.remove k a = ok (.Ok b)) :
    good b ∧ val s b * s.z ^ k.val = val s a := by
  induction a generalizing b with
  | End => rw [verin_checking.core.jet.remove] at h; simp at h; subst b; exact ⟨trivial,by simp [val]⟩
  | More x a ih =>
    rw [verin_checking.core.jet.remove] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    split at h
    · simp at h
    obtain ⟨n,hn,h⟩ := splitBind h
    pair_return r,hr from h
    obtain ⟨vr,er⟩ := ih va.2 hr
    simp at h; subst b
    refine ⟨⟨va.1,vr⟩,?_⟩
    rw [val,add_mul,er,val]
    have eq : x.degree.val = n.val + k.val := by have d := UScalar.sub_equiv x.degree k; rw [hn] at d; have := d.2.1; omega
    simp only [term,weight,eq,pow_add]; ring
