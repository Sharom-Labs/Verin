module
public import Verin.Verified.Checking.Structure.Derivative
public import Verin.Verified.Checking.Structure.Biquadratic
public import Verin.Verified.Checking.Structure.ZassenhausReplay
public import Verin.Verified.Checking.Claim.Identity
public import Verin.Verified.Checking.Isolation.Tower
public import Verin.Rules.AlgebraicNumbers
import all Verin.Extracted.Checking.Gaussian

/-! Compose the extracted identity verdict with structure replay. Reading an
operation's public syntax into the common ring is an adapter obligation:
fractions retain their presented numerator and denominator, and factor bases
and exponents are read from the product, not from a refactorization. -/
@[expose] public noncomputable section
namespace Verin.Verified.Checking.Structure
open Aeneas Std Result Polynomial
open verin_checking.core.identity verin_checking.core.structure
open verin_checking.core.claim verin_checking.core.closed
open Poly (Exec)
open Poly.Multivariate Identity Claim

variable {n : ℕ} {o : Order} {run : Exec}

/-- The witness replayed for one indeterminate. A global identity is also a
local identity, with the independent combination equal to one. -/
inductive AxisReplay (n : ℕ) (o : Order) (run : Exec)
    (p q : GaussianPolynomial) (i : Fin n) : Prop where
  | global {a b one} : Identity.Valid n o a → Identity.Valid n o b → Represents n o one 1 →
      bezout p q a b one run = ok (.Ok true) → AxisReplay n o run p q i
  | localized {a b axis} : i.val = axis.val → Identity.Valid n o a → Identity.Valid n o b →
      local_bezout p q a b axis run = ok (.Ok true) → AxisReplay n o run p q i

theorem axis_sound {p q : GaussianPolynomial} {i : Fin n} (hp : Identity.Valid n o p) (hq : Identity.Valid n o q)
    (r : AxisReplay n o run p q i) : Local i (poly n p) (poly n q) := by
  cases r with
  | global ha hb ho h =>
    exact ⟨_,_,by rw [bezout_identity hp hq ha hb ho h]; simp⟩
  | localized eq ha hb h =>
    obtain ⟨j,ej,proof⟩ := local_bezout_sound hp hq ha hb h
    have e : j = i := Fin.ext (ej.trans eq.symm)
    rwa [e] at proof

inductive RelativeReplay (n : ℕ) (o : Order) (run : Exec)
    (p q : GaussianPolynomial) : Prop where
  | global {a b one} : Identity.Valid n o a → Identity.Valid n o b → Represents n o one 1 →
      bezout p q a b one run = ok (.Ok true) → RelativeReplay n o run p q
  | localized : (poly n p ≠ 0 ∨ poly n q ≠ 0) →
      (∀ i, AxisReplay n o run p q i) → RelativeReplay n o run p q

theorem relative_sound {p q : GaussianPolynomial} (hp : Identity.Valid n o p) (hq : Identity.Valid n o q)
    (r : RelativeReplay n o run p q) : IsRelPrime (poly n p) (poly n q) := by
  cases r with
  | global ha hb ho h => exact bezout_sound hp hq ha hb ho h
  | localized ne h => exact relative_of_local ne (fun i => axis_sound hp hq (h i))

def SquarefreeReplay (n : ℕ) (o : Order) (run : Exec) (p : GaussianPolynomial) : Prop :=
  poly n p ≠ 0 ∧ ∀ i : Fin n, ∃ q axis, i.val = axis.val ∧ Identity.Valid n o q ∧
    verin_checking.core.structure.partial p q axis run = ok (.Ok true) ∧ AxisReplay n o run p q i

theorem squarefree_sound {p : GaussianPolynomial} (hp : Identity.Valid n o p)
    (r : SquarefreeReplay n o run p) : Squarefree (poly n p) := by
  apply squarefree_of_local r.1
  intro i
  obtain ⟨q,axis,ei,hq,der,h⟩ := r.2 i
  obtain ⟨j,ej,eq⟩ := partial_sound hp hq der
  have e : j = i := Fin.ext (ej.trans ei.symm)
  rw [e] at eq
  rw [eq]
  exact axis_sound hp hq h

/-- Proof of irreducibility in the rational coefficient field, not in its
Gaussian extension (for instance `x² + 1` is reducible there). -/
inductive RationalReplay : ℚ[X] → Prop where
  | linear {a b : ℚ} : a ≠ 0 → RationalReplay (C a * X + C b)
  | quadratic {a b c k : I64} : verin_checking.core.irreducible.quadratic a b c k = ok true →
      RationalReplay (C (a.val : ℚ) * X^2 + C (b.val : ℚ) * X + C (c.val : ℚ))
  | biquadratic {b c d k₁ k₂ k₃ : I64} : c.val = b.val - 2 → d.val = b.val + 2 →
      verin_checking.core.irreducible.quadratic 1#i64 b 1#i64 k₁ = ok true →
      verin_checking.core.irreducible.quadratic 1#i64 0#i64 c k₂ = ok true →
      verin_checking.core.irreducible.quadratic 1#i64 0#i64 d k₃ = ok true →
      RationalReplay (X^4 + C (b.val : ℚ) * X^2 + 1)

  | shifted_square {a b c d r B C' s lo hi k l h : I64} :
      verin_checking.core.irreducible.quartic_shift a b c d r = ok (some (B,C')) →
      verin_checking.core.irreducible.quartic_square_sides B C' s = ok (some (lo,hi)) →
      verin_checking.core.irreducible.quadratic 1#i64 B C' k = ok true →
      verin_checking.core.irreducible.quadratic 1#i64 0#i64 lo l = ok true →
      verin_checking.core.irreducible.quadratic 1#i64 0#i64 hi h = ok true →
      RationalReplay (X^4+C (d.val : ℚ)*X^3+C (b.val : ℚ)*X^2+C (a.val : ℚ)*X+C (c.val : ℚ))
  | shifted_nonsquare {a b c d r B C' nc k l : I64} :
      verin_checking.core.irreducible.quartic_shift a b c d r = ok (some (B,C')) →
      nc.val = -C'.val →
      verin_checking.core.irreducible.quadratic 1#i64 B C' k = ok true →
      verin_checking.core.irreducible.quadratic 1#i64 0#i64 nc l = ok true →
      RationalReplay (X^4+C (d.val : ℚ)*X^3+C (b.val : ℚ)*X^2+C (a.val : ℚ)*X+C (c.val : ℚ))
  | zassenhaus {f : Poly.ZP} : ZassenhausReplay f →
      RationalReplay ((Poly.zVal f).map (Int.castRingHom ℚ))
  | neg {f : ℚ[X]} : RationalReplay f → RationalReplay (-f)

theorem rational_sound {f : ℚ[X]} (h : RationalReplay f) : Irreducible f := by
  induction h with
  | linear h => exact linear_sound h
  | quadratic h => exact quadratic_sound h
  | biquadratic ec ed h₁ h₂ h₃ =>
    apply biquadratic_sound
    · simpa using quadratic_sound h₁
    · simpa [ec] using quadratic_sound h₂
    · simpa [ed] using quadratic_sound h₃
  | shifted_square shift sides mid low high =>
    exact quartic_shift_sound shift (quartic_square_sides_sound sides mid low high)
  | shifted_nonsquare shift neg mid side =>
    exact quartic_shift_sound shift (quartic_nonsquare_sound neg mid side)
  | zassenhaus h => exact h.sound
  | neg _ ih =>
    rw [← neg_one_mul, irreducible_isUnit_mul (isUnit_one.neg : IsUnit (-1 : ℚ[X]))]
    exact ih

/-- Interpret a rational univariate polynomial in the selected indeterminate. -/
def atAxis (i : Fin n) (q : ℚ[X]) : GPoly n :=
  q.eval₂ (MvPolynomial.C.comp (algebraMap ℚ _)) (MvPolynomial.X i)

inductive FactorReplay (n : ℕ) (o : Order) (run : Exec) : GPoly n → Prop where
  | rational (i : Fin n) {f : ℚ[X]} : RationalReplay f → FactorReplay n o run (atAxis i f)
  | multivariate {p : GaussianPolynomial} : Identity.Valid n o p → SquarefreeReplay n o run p →
      (∃ i j, i ≠ j ∧ (poly n p).degreeOf i ≠ 0 ∧ (poly n p).degreeOf j ≠ 0) →
      FactorReplay n o run (poly n p)

def FactorStructure (p : GPoly n) : Prop :=
  (∃ (i : Fin n) (f : ℚ[X]), p = atAxis i f ∧ Irreducible f) ∨
    (Squarefree p ∧ ∃ i j, i ≠ j ∧ p.degreeOf i ≠ 0 ∧ p.degreeOf j ≠ 0)

theorem factor_structure_sound {p : GPoly n} (h : FactorReplay n o run p) : FactorStructure p := by
  cases h with
  | rational i h => exact Or.inl ⟨i,_,rfl,rational_sound h⟩
  | multivariate hp h multi => exact Or.inr ⟨squarefree_sound hp h,multi⟩

variable {w : Usize} {l r : Subject} {env : Environment} {lits : LitTable}

/-- The expression adapter presents an explicit list of bases and powers.
The returned polynomial fraction must be that product (before evaluation at
any particular assignment). This is a reading premise, not an assertion of
irreducibility or square-freeness. -/
def ProductRead (w : Usize) (l r : Subject) (lits : LitTable) (run : Exec)
    (scale : ℚ) (parts : List (GPoly w.val × ℕ)) : Prop :=
  ∃ f, inspect w r (root l) lits run = ok (.Ok f) ∧
    poly w.val f.top = (MvPolynomial.C (algebraMap ℚ _ scale) *
      (parts.map fun (p,k) => p^k).prod) * poly w.val f.bottom

def DisjointReplay (w : Usize) (o : Order) (run : Exec) (p q : GPoly w.val × ℕ) : Prop :=
  ∃ pp qq, Represents w.val o pp p.1 ∧ Represents w.val o qq q.1 ∧ RelativeReplay w.val o run pp qq

theorem disjoint_sound {p q : GPoly w.val × ℕ} (h : DisjointReplay w o run p q) :
    IsRelPrime p.1 q.1 := by
  obtain ⟨pp,qq,hp,hq,r⟩ := h
  rw [← hp.2, ← hq.2]
  exact relative_sound hp.1 hq.1 r

/-- The input and output have the same value and domain, and each base in
the output's product reading has proved structure and positive multiplicity. -/
theorem factor_sound (table : Table env lits) (vl : ValidSubject l) (vr : ValidSubject r)
    (identity : proves w l r lits run = ok (.Ok true))
    {scale : ℚ} {factors : List (GPoly w.val × ℕ)} (read : ProductRead w l r lits run scale factors)
    (parts : ∀ part ∈ factors, 0 < part.2 ∧ FactorReplay w.val o run part.1)
    (disjoint : factors.Pairwise (DisjointReplay w o run)) :
    (∀ z, States env l z ↔ States env r z) ∧ ProductRead w l r lits run scale factors ∧
      (∀ part ∈ factors, 0 < part.2 ∧ FactorStructure part.1) ∧
      factors.Pairwise (fun p q => IsRelPrime p.1 q.1) := by
  exact ⟨expand_sound table vl vr identity, read,
    fun p hp => ⟨(parts p hp).1,factor_structure_sound (parts p hp).2⟩,
    disjoint.imp disjoint_sound⟩

/-- A factorization certificate shares the same replay and conclusion. -/
theorem factorization_sound (table : Table env lits) (vl : ValidSubject l) (vr : ValidSubject r)
    (identity : proves w l r lits run = ok (.Ok true))
    {scale : ℚ} {factors : List (GPoly w.val × ℕ)} (read : ProductRead w l r lits run scale factors)
    (parts : ∀ part ∈ factors, 0 < part.2 ∧ FactorReplay w.val o run part.1)
    (disjoint : factors.Pairwise (DisjointReplay w o run)) :
    (∀ z, States env l z ↔ States env r z) ∧ ProductRead w l r lits run scale factors ∧
      (∀ part ∈ factors, 0 < part.2 ∧ FactorStructure part.1) ∧
      factors.Pairwise (fun p q => IsRelPrime p.1 q.1) :=
  factor_sound table vl vr identity read parts disjoint

/-- Cancelling preserves definedness and gives a coprime numerator and
denominator in the output's presented polynomial ring. -/
theorem cancel_sound (table : Table env lits) (vl : ValidSubject l) (vr : ValidSubject r)
    (identity : proves w l r lits run = ok (.Ok true)) {f : Form}
    (read : inspect w r (root l) lits run = ok (.Ok f))
    (h : RelativeReplay w.val Lex run f.top f.bottom) :
    (∀ z, States env l z ↔ States env r z) ∧ IsRelPrime (poly w.val f.top) (poly w.val f.bottom) := by
  have valid := inspect_ok table vr read
  exact ⟨expand_sound table vl vr identity,relative_sound valid.top valid.bottom h⟩

/-- The existing root-selection argument can use replay instead of a
factorizer's assertion that its output is irreducible. -/
theorem minimal_replay_sound {z : ℂ} {box : Set ℂ} {p q r : ℚ[X]} {m : ℕ}
    (inside : z ∈ box) (zero : aeval z p = 0) (factors : p = q^m*r)
    (excluded : ∀ y ∈ box, aeval y r ≠ 0) (replay : RationalReplay q) :
    aeval z q = 0 ∧ q * C q.leadingCoeff⁻¹ = minpoly ℚ z :=
  Verin.Rules.minimalPolynomialCertificate inside zero factors excluded (rational_sound replay)

/-- Direct quotient annihilation and independent irreducibility together
identify the minimal polynomial; no winding-count verdict is needed. -/
theorem minimal_tower_replay_sound {e : ClosedKind} {z : ℂ} {p : verin_checking.core.solutions.Coeffs}
    {w : Usize} {c : verin_checking.core.solutions.Combination}
    (table : Table env lits) (valid : Checking.Valid e) (value : Checking.source env e = .number z)
    (relations : Solutions.OnCase env c)
    (zero : verin_checking.core.isolation.annuls w p e c lits run = ok (.Ok true))
    (replay : RationalReplay (Isolation.rationalPoly env p)) :
    let q := Isolation.rationalPoly env p
    q * C q.leadingCoeff⁻¹ = minpoly ℚ z :=
  Isolation.minimal_sound table valid value relations zero (rational_sound replay)

end Verin.Verified.Checking.Structure
