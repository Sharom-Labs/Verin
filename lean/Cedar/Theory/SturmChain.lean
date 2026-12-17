module
public import Cedar.Theory.SturmCount
@[expose] public section
namespace Cedar.Theory.Sturm
open Polynomial SignType

/-- Pseudo-division with the sign correction and positive content removal
in `roots/sturm.rs`. The multiplier can change at every step. -/
inductive Chain : ℝ[X] → ℝ[X] → List ℝ[X] → Prop
  | last {p} (hp : p ≠ 0) : Chain p 0 [p]
  | step {p q r l} (hp : p ≠ 0) (hq : q ≠ 0) (c : ℝ) (hc : 0 < c)
      (div : q ∣ C c * (-p) - r) (smaller : r.degree < q.degree)
      (tail : Chain q r l) : Chain p q (p :: l)

lemma remainder {p q r : ℝ[X]} {a b c : ℝ} (nq : q ≠ 0) (na : 0 < a) (nb : 0 < b) (nc : 0 < c)
    (div : C b * q ∣ C c * (-(C a * p)) - r) (small : r.degree < (C b * q).degree) :
    r = C (c*a) * (-p % q) := by
  rw [degree_C_mul nb.ne'] at small
  have h := (dvd_mul_left q (C b)).trans div
  have k : q ∣ C (c*a) * (-p) - C (c*a) * (-p % q) := by
    rw [← mul_sub]; apply dvd_mul_of_dvd_right
    exact ⟨-p / q, by rw [sub_eq_iff_eq_add',EuclideanDomain.mod_add_div]⟩
  rw [← mul_neg,← mul_assoc,← map_mul] at h
  have e := mod_eq_of_dvd_sub (show q ∣ r - C (c*a) * (-p % q) by simpa using dvd_sub k h)
  rwa [(mod_eq_self_iff nq).mpr small,(mod_eq_self_iff nq).mpr (by
    rw [degree_C_mul (mul_pos nc na).ne']; exact degree_mod_lt _ nq)] at e

lemma Chain.signs {p q : ℝ[X]} {l : List ℝ[X]} (h : Chain p q l) (x : ℝ)
    {f g : ℝ[X]} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ep : p = C a * f) (eq : q = C b * g) :
    (l.map (eval x)).map sign = ((sturmSeq f g).map (eval x)).map sign := by
  induction h generalizing a b f g with
  | last hp =>
    have z := (mul_eq_zero.mp eq.symm).resolve_left (C_ne_zero.mpr hb.ne')
    have nf : f ≠ 0 := fun e => hp (by rw [ep,e,mul_zero])
    simp [z,sturmSeq_zero_right,nf,ep,sign_mul,sign_pos ha]
  | @step p q r l hp hq c hc div small tail ih =>
    have nf : f ≠ 0 := fun e => hp (by rw [ep,e,mul_zero])
    have ng : g ≠ 0 := fun e => hq (by rw [eq,e,mul_zero])
    rw [ep,eq] at div; rw [eq] at small
    have e := remainder ng ha hb hc div small
    rw [sturmSeq_cons nf,List.map_cons,List.map_cons,List.map_cons,List.map_cons,
      ih hb (mul_pos hc ha) eq e,ep,eval_mul,eval_C,sign_mul,sign_pos ha,one_mul]

theorem Chain.variations_eq {p q : ℝ[X]} {l : List ℝ[X]} (h : Chain p q l) (x : ℝ) :
    (l.map (eval x)).signVariations = variations p q x :=
  List.signVariations_congr (h.signs x zero_lt_one zero_lt_one (by simp) (by simp))
end Cedar.Theory.Sturm
