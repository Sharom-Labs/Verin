module
public import Cedar.Verified.Poly.SubRow
@[expose] public section
open Aeneas Std Result WP Polynomial
namespace Cedar.Verified.Poly

variable {α R : Type} [CommRing R] {f : α → R} {xs : List α} {d i : Nat} {b t r q : R[X]}

theorem expansion (h : xs.length = d+1) : dense f xs = part f xs d + C ((dense f xs).coeff d)*X^d := by
  rw [dense_coeff,dense,h,part]

theorem topTerm (h : trimmed f xs) (l : xs.length = d+1) :
    (dense f xs).degree = d ∧ (dense f xs).leadingCoeff = f xs[d] := by
  have e := dense_degree h (by omega)
  rw [l,Nat.add_sub_cancel] at e
  have nd : (dense f xs).natDegree = d := natDegree_eq_of_degree_eq_some e
  exact ⟨e,by rw [← coeff_natDegree,nd,inside _ _ _ (by omega)]⟩

theorem truncateAt (h : ∀ j, i ≤ j → (dense f xs).coeff j = 0) : part f xs i = dense f xs := by
  ext j; rw [part_coeff]; split
  · exact (dense_coeff _ _ _).symm
  · exact (h _ (by omega)).symm

theorem writeAt (f : α → R) (xs : List α) (i : Nat) (a : α) (h : i < xs.length) :
    dense f (xs.set i a) = dense f xs + C (f a - (dense f xs).coeff i) * X^i := by
  rw [dense_set _ _ _ _ h,inside _ _ _ h]

/-- At index i the remaining quotient slots are zero and all powers from i+d
    upwards have been eliminated. The dividend t may include a pseudo-factor. -/
structure Stage (b t : R[X]) (d i : Nat) (r q : R[X]) : Prop where
  law : t = q*b + r
  high : ∀ j, i+d ≤ j → r.coeff j = 0
  low : ∀ j, j < i → q.coeff j = 0

theorem Stage.skip (h : Stage b t d (i+1) r q) (e : r.coeff (i+d) = 0) : Stage b t d i r q := by
  refine ⟨h.law,?_,fun j hj => h.low j (by omega)⟩
  intro j hj; by_cases eq : j = i+d
  · rwa [eq]
  exact h.high _ (by omega)

theorem Stage.next (h : Stage b t d (i+1) r q) (hb : ∀ j, d < j → b.coeff j = 0)
    (s a : R) (cancel : a*b.coeff d = s*r.coeff (i+d)) :
    Stage b (C s*t) d i (C s*r-C a*X^i*b) (C s*q+C a*X^i) := by
  constructor
  · rw [h.law]; ring
  · intro j hj
    rw [coeff_sub,coeff_C_mul,mul_right_comm (C a),coeff_mul_X_pow',ite_eq_left (by omega),coeff_C_mul]
    by_cases eq : j = i+d
    · subst j; rw [Nat.add_sub_cancel_left,cancel,sub_self]
    rw [h.high _ (by omega),hb _ (by omega)]; ring
  · intro j hj; rw [coeff_add,coeff_C_mul,h.low _ (by omega),coeff_C_mul_X_pow]; simp [show j ≠ i by omega]

theorem Stage.reduce (h : Stage b t d (i+1) r q) (hb : ∀ j, d < j → b.coeff j = 0)
    (a : R) (cancel : a*b.coeff d = r.coeff (i+d)) :
    Stage b t d i (r-C a*X^i*b) (q+C a*X^i) := by
  simpa using h.next hb 1 a (by simpa using cancel)

def budget (k m : Nat) := k+(k+m+m)+1

def allowance (n m : Nat) : Nat → Nat
  | 0 => n+1
  | i+1 => budget (allowance n m i) m

theorem allowance_mono (n m : Nat) : Monotone (allowance n m) := by
  apply monotone_nat_of_le_succ; intro i; rw [allowance]; unfold budget; omega

def Updated (B : α → Prop) (f : α → R) (b t : R[X]) (d i : Nat) (r q : Buf α)
    (out : core.result.Result Unit ErrorP × Buf α × Buf α) :=
  out.1 = .Ok () ∧ out.2.1.val.length = r.val.length ∧ out.2.2.val.length = q.val.length ∧
  Fits B out.2.1.val ∧ Fits B out.2.2.val ∧ Stage b t d i (dense f out.2.1.val) (dense f out.2.2.val)

end Cedar.Verified.Poly
