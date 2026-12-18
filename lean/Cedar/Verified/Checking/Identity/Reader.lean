module
public import Cedar.Verified.Checking.Identity.Cross
public import Cedar.Verified.Checking.Reading

/-! Composition at the reader boundary. The adapter must preserve evaluation
    when packing sparse pairs and collect the denominator and restrictions
    of each side, including unshared guards. The two lists need not coincide.
    Common guards may be included in the shared definedness condition. -/
@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.identity
open cedar_polynomials.multivariate
namespace Cedar.Verified.Checking.Identity
open Poly (Exec)
open Poly.Multivariate Returned
variable {n : ℕ} {o : Order} {run : Exec}
variable {a b c d z : GaussianPolynomial}
open cedar_checking.core.reading (Fraction ReadingAlgebra)
open cedar_checking.core.closed (ClosedKind)
open Reading (AlgebraSpec holds atomsDefined reading_spec)

variable {A P : Type} {ops : ReadingAlgebra A P} {alg : A} {env : Environment}
  {v : P → ℂ} {φ : GPoly n →+* ℂ}

/-- Packing a fraction does not require a shared sparse support. -/
structure Packed (n : ℕ) (o : Order) (φ : GPoly n →+* ℂ) (v : P → ℂ)
    (f : Fraction P) (a b : GaussianPolynomial) (s : Guards) (guards : Prop) : Prop where
  num : Valid n o a
  den : Valid n o b
  factors : WellFormed n o s
  numerator : v f.numerator = φ (poly n a)
  denominator : v f.denominator = φ (poly n b)
  domain : Avoids φ s ↔ guards ∧ v f.denominator ≠ 0 ∧ holds v f.restrictions

/-- Equality of guarded *partial* tree denotations, including the case
    where only the discarded atom of a cancelled subexpression is missing. -/
theorem readerIdentity (spec : AlgebraSpec ops alg env v)
    {l r : ClosedKind} {xs ys : Aeneas.Std.Slice cedar_arithmetic.rational.Rational}
    (tx : Table env xs) (ty : Table env ys) (vl : Checking.Valid l) (vr : Checking.Valid r)
    {x y : Fraction P}
    (rx : cedar_checking.core.reading.read ops alg l xs run = ok (.Ok (some x)))
    (ry : cedar_checking.core.reading.read ops alg r ys run = ok (.Ok (some y)))
    {s t : Guards} {gl gr : Prop} [Decidable gl] [Decidable gr]
    (left : Packed n o φ v x a b s gl) (right : Packed n o φ v y c d t gr)
    (atoms : atomsDefined env l ↔ atomsDefined env r)
    (cross : cross_products a b c d run = ok (.Ok true))
    (lr : vanish_together s t run = ok (.Ok true)) (rl : vanish_together t s run = ok (.Ok true)) :
    (if gl then sourceDenotation env l else none) = (if gr then sourceDenotation env r else none) := by
  obtain ⟨_,dl,el⟩ := reading_spec spec tx l vl run rx
  obtain ⟨_,dr,er⟩ := reading_spec spec ty r vr run ry
  obtain ⟨dom,values⟩ := identity_sound left.num left.den right.num right.den left.factors
    right.factors cross lr rl φ
  rw [left.domain,right.domain] at dom
  by_cases h : gl ∧ sourceDenotation env l ≠ none
  · obtain ⟨al,bl,cl⟩ := dl.mp h.2
    obtain ⟨g,br,cr⟩ := dom.mp ⟨h.1,bl,cl⟩
    rw [ite_eq_left h.1,ite_eq_left g,el ⟨al,bl,cl⟩,er ⟨atoms.mp al,br,cr⟩,
      left.numerator,left.denominator,right.numerator,right.denominator]
    rw [left.denominator] at bl; rw [right.denominator] at br
    exact congrArg some (values bl br)
  · have k : ¬ (gr ∧ sourceDenotation env r ≠ none) := by
      rintro ⟨g,dv⟩
      obtain ⟨ar,br,cr⟩ := dr.mp dv
      obtain ⟨g',bl,cl⟩ := dom.mpr ⟨g,br,cr⟩
      exact h ⟨g',dl.mpr ⟨atoms.mpr ar,bl,cl⟩⟩
    have absent (p : Prop) [Decidable p] (x : Option ℂ) (e : ¬ (p ∧ x ≠ none)) :
        (if p then x else none) = none := by
      split
      · rename_i hp; exact not_ne_iff.mp (fun hn => e ⟨hp,hn⟩)
      · rfl
    rw [absent gl _ h,absent gr _ k]
