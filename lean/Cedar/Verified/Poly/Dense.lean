module
public import Cedar.Verified.Unique
public import Cedar.Extracted.Polynomials.Model
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
@[expose] public section
open Polynomial
namespace Cedar.Verified.Poly

variable {α R : Type} [CommRing R]

def Fits (P : α → Prop) (xs : List α) := ∀ i, ∀ h : i < xs.length, P xs[i]

def trimmed (f : α → R) (xs : List α) := ∀ h : 0 < xs.length, f xs[xs.length-1] ≠ 0

def atD (f : α → R) (xs : List α) (i : Nat) := if h : i < xs.length then f xs[i] else 0

noncomputable def part (f : α → R) (xs : List α) : Nat → R[X]
  | 0 => 0
  | n+1 => part f xs n + C (atD f xs n) * X^n

noncomputable def dense (f : α → R) (xs : List α) := part f xs xs.length

variable {P Q : α → Prop} {f : α → R} {xs ys : List α} {a : α} {i n : Nat}

theorem Fits.mono (h : Fits P xs) (le : ∀ x, P x → Q x) : Fits Q xs := fun j hj => le _ (h j hj)

theorem Fits.append (h : Fits P xs) (p : P a) : Fits P (xs ++ [a]) := by
  intro j hj
  by_cases lt : j < xs.length
  · rw [List.getElem_append_left lt]; exact h _ _
  · rw [List.getElem_append_right (by omega)]; simp at hj
    simpa [show j-xs.length = 0 by omega] using p

theorem Fits.set (h : Fits P xs) (i : Nat) (p : P a) : Fits P (xs.set i a) := by
  intro j hj
  by_cases eq : i = j
  · subst j; rw [List.getElem_set_self]; exact p
  · rw [List.getElem_set_ne eq]; exact h _ _

theorem Fits.take (h : Fits P xs) (n : Nat) : Fits P (xs.take n) := by
  intro j hj; rw [List.getElem_take]; exact h _ _

theorem part_coeff (f : α → R) (xs : List α) (n i : Nat) :
    (part f xs n).coeff i = if i < n then atD f xs i else 0 := by
  induction n with
  | zero => simp [part]
  | succ n ih =>
    rw [part,coeff_add,ih,coeff_C_mul_X_pow]
    split_ifs <;> first | omega | simp_all

theorem dense_coeff (f : α → R) (xs : List α) (i : Nat) : (dense f xs).coeff i = atD f xs i := by
  rw [dense,part_coeff]; split <;> simp_all [atD]

theorem inside (f : α → R) (xs : List α) (i : Nat) (h : i < xs.length) :
    (dense f xs).coeff i = f xs[i] := by simp [dense_coeff,atD,h]

theorem outside (f : α → R) (xs : List α) (i : Nat) (h : xs.length ≤ i) :
    (dense f xs).coeff i = 0 := by simp [dense_coeff,atD,Nat.not_lt.mpr h]

theorem part_more (f : α → R) (xs : List α) (n : Nat) (h : xs.length ≤ n) : part f xs n = dense f xs := by
  ext i; rw [part_coeff,dense_coeff]; split; rfl; simp [atD,show ¬i < xs.length by omega]

theorem part_take (f : α → R) (xs : List α) (n : Nat) : dense f (xs.take n) = part f xs n := by
  ext i; rw [dense_coeff,part_coeff]; simp [atD]; split_ifs <;> simp_all

theorem dense_push (f : α → R) (xs : List α) (a : α) :
    dense f (xs ++ [a]) = dense f xs + C (f a) * X^xs.length := by
  have h := part_take f (xs ++ [a]) xs.length
  simp at h
  unfold dense; rw [List.length_append,List.length_singleton,part,← h]
  simp [atD,dense]

theorem dense_set (f : α → R) (xs : List α) (i : Nat) (a : α) (h : i < xs.length) :
    dense f (xs.set i a) = dense f xs + C (f a - f xs[i]) * X^i := by
  ext j; rw [coeff_add,coeff_C_mul_X_pow]
  by_cases eq : i = j
  · subst j; rw [inside _ _ _ (by simpa),inside _ _ _ h,List.getElem_set_self]; simp
  · simp [dense_coeff,atD,Ne.symm eq,List.getElem_set_ne eq]

theorem dense_zero (f : α → R) (a : α) (ha : f a = 0) (n : Nat) : dense f (List.replicate n a) = 0 := by
  ext i; simp [dense_coeff,atD,ha]

theorem dense_degree (h : trimmed f xs) (pos : 0 < xs.length) :
    (dense f xs).degree = ↑(xs.length-1) := by
  have nz : (dense f xs).coeff (xs.length-1) ≠ 0 := by rw [inside _ _ _ (by omega)]; exact h pos
  have ne : dense f xs ≠ 0 := by intro e; simp [e] at nz
  rw [degree_eq_natDegree ne,natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr (fun m hm => outside _ _ m (by omega))) nz]

/-- A length and a polynomial prefix specify every coefficient pushed so far. -/
def Builds (P : α → Prop) (f : α → R) (p : R[X]) (xs : List α) (n : Nat) :=
  xs.length = n ∧ Fits P xs ∧ ∀ i, ∀ h : i < xs.length, f xs[i] = p.coeff i

variable {p : R[X]}

theorem start (P : α → Prop) (f : α → R) (p : R[X]) : Builds P f p [] 0 := by simp [Builds,Fits]

theorem Builds.push (b : Builds P f p xs n) (ha : P a) (e : f a = p.coeff n) :
    Builds P f p (xs ++ [a]) (n+1) := by
  refine ⟨by simp [b.1],b.2.1.append ha,?_⟩
  intro j hj
  by_cases lt : j < xs.length
  · rw [List.getElem_append_left lt]; exact b.2.2 _ _
  · have len := b.1; simp at hj
    rw [List.getElem_append_right (by omega)]; simp [show j = n by omega,e,len]

theorem Builds.finish (b : Builds P f p xs n) (endz : ∀ i, n ≤ i → p.coeff i = 0) : dense f xs = p := by
  ext i
  by_cases lt : i < xs.length
  · rw [inside _ _ _ lt]; exact b.2.2 _ _
  · rw [outside _ _ _ (by omega),endz i (by rw [← b.1]; omega)]

end Cedar.Verified.Poly
