module

public import Cedar.Verified.Poly.Monomial
public import Cedar.Verified.Poly.DivisionTrace

/-! Multiplying a sparse polynomial by one term. The monomial product is the
    proved `monomialMultiply`; the coefficient product is an arithmetic
    primitive whose partial correctness (for every run, with no size or
    readiness assumption) is taken as an explicit premise. -/
public section
namespace Cedar.Verified.Poly.Multivariate
open Aeneas Std Result ControlFlow cedar_polynomials.multivariate

private theorem bindOk {α β : Type} {x : Result α} {k : α → Result β} {y : β}
    (h : Aeneas.Std.bind x k = ok y) : ∃ a, x = ok a ∧ k a = ok y := by
  cases x <;> simp_all

/-- Partial correctness of the integer product: whenever it returns a value,
that value is a valid integer equal to the product. -/
def zProductPartial (run : Exec) : Prop :=
  ∀ x y z, valid x → valid y →
    cedar_arithmetic.integer.arithmetic.Integer.multiply x y run = ok (.Ok z) →
    valid z ∧ value z = value x * value y

/-- Partial correctness of the rational product. -/
def qProductPartial (run : Exec) : Prop :=
  ∀ x y z, Normal x → Normal y →
    cedar_arithmetic.rational.Rational.multiply x y run = ok (.Ok z) →
    Normal z ∧ ratValue z = ratValue x * ratValue y

/-- How one input term and its output term are related. -/
def scaled {C R : Type} [CommSemiring R] (read : C → R) (ok : C → Prop) (n : Nat) (m : M) (c : R)
    (t u : M × C) : Prop :=
  validMonomial n u.1 ∧ power n u.1 = power n t.1 + power n m ∧ ok u.2 ∧ read u.2 = read t.2 * c

private theorem pushOk {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) :
    w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp only [ok.injEq] at h
    subst h
    simp [alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val]
  · simp at h

private theorem vecRead {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  have s : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i
      ⦃ x => x = v.val[i.val] ⦄ := by
    step
    assumption
  cases eq : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i <;>
    simp [eq, WP.spec_ok, WP.spec_vis, WP.spec_div] at s ⊢
  exact s

private theorem forall₂Mem {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ y ∈ l2, ∃ x ∈ l1, R x y
  | _, _, .nil => by simp
  | _, _, .cons r rest => by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, by simp, r⟩
    · obtain ⟨x, hx, rx⟩ := forall₂Mem rest y hy
      exact ⟨x, by simp [hx], rx⟩

private theorem forall₂Pairwise {α β : Type} {R : α → β → Prop} {P : α → α → Prop} {Q : β → β → Prop}
    (map : ∀ a b a' b', R a a' → R b b' → P a b → Q a' b') :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → l1.Pairwise P → l2.Pairwise Q
  | _, _, .nil, _ => .nil
  | _, _, .cons r rest, hp => by
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨fun y hy => ?_, forall₂Pairwise map rest hp.2⟩
    obtain ⟨x, hx, rx⟩ := forall₂Mem rest y hy
    exact map _ _ _ _ r rx (hp.1 x hx)

theorem scaledSum {C R : Type} [CommSemiring R] {read : C → R} {okC : C → Prop} {n : Nat} {m : M} {c : R}
    {src out : List (M × C)} (h : List.Forall₂ (scaled read okC n m c) src out) :
    sparse read n out = sparse read n src * MvPolynomial.monomial (power n m) c := by
  induction h with
  | nil => simp [sparse]
  | cons r _ ih =>
    rename_i t u _ _
    obtain ⟨_, pu, _, vu⟩ := r
    simp only [sparse, ih, add_mul, MvPolynomial.monomial_mul_monomial, pu, vu]

theorem scaledCanonical {C R : Type} [CommRing R] [NoZeroDivisors R] {read : C → R} {okC : C → Prop}
    {n : Nat} {o : Order} {m : M} {c : R} (hc : c ≠ 0) {src out : List (M × C)}
    (h : List.Forall₂ (scaled read okC n m c) src out) (hs : canonical read okC n o src) :
    canonical read okC n o out := by
  refine ⟨fun u hu => ?_, forall₂Pairwise ?_ h hs.2⟩
  · obtain ⟨t, ht, vu, _, oku, ru⟩ := forall₂Mem h u hu
    exact ⟨vu, oku, by rw [ru]; exact mul_ne_zero (hs.1 t ht).2.2 hc⟩
  · intro a b a' b' ra rb lab
    rw [ra.2.1, rb.2.1, add_comm (power n b.1), add_comm (power n a.1)]
    exact lt_shift _ lab

end Cedar.Verified.Poly.Multivariate
