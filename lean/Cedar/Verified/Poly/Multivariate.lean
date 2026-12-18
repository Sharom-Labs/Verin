module
public import Cedar.Verified.Poly.Trim
public import Mathlib.Algebra.MvPolynomial.Basic
import all Aeneas.Std.Scalar.Ops.Add

@[expose] public section
open Aeneas Std Result cedar_polynomials.multivariate
open scoped BigOperators
namespace Cedar.Verified.Poly.Multivariate

noncomputable section

abbrev M := monomial.Monomial
abbrev Order := monomial.MonomialOrder
abbrev ZS := integer.MultivariateIntegerPolynomial
abbrev QS := rational.MultivariateRationalPolynomial
abbrev Power (n : Nat) := Fin n →₀ ℕ
abbrev Polynomial (n : Nat) (R : Type) [CommSemiring R] := MvPolynomial (Fin n) R

/-- Read only the live prefix of the inline buffer. -/
def exponents (m : M) : List U32 :=
  match m.exponents with
  | .Inline n xs => xs.val.take n.val
  | .Heap xs => xs.val

def validMonomial (n : Nat) (m : M) : Prop :=
  (exponents m).length = n ∧ match m.exponents with
  | .Inline live _ => live.val ≤ 7
  | .Heap _ => 7 < n

def power (n : Nat) (m : M) : Power n :=
  Finsupp.equivFunOnFinite.symm fun i => ((exponents m)[i.val]?.map UScalar.val).getD 0

def degree {n : Nat} (m : Power n) : Nat := ∑ i : Fin n, m i

def lexLT {n : Nat} (a b : Power n) : Prop :=
  ∃ i : Fin n, a i < b i ∧ ∀ j : Fin n, j < i → a j = b j

def grevlexTieLT {n : Nat} (a b : Power n) : Prop :=
  ∃ i : Fin n, b i < a i ∧ ∀ j : Fin n, i < j → a j = b j

def lt {n : Nat} (o : Order) (a b : Power n) : Prop :=
  match o with
  | .Lexicographic => lexLT a b
  | .GradedLexicographic => degree a < degree b ∨ (degree a = degree b ∧ lexLT a b)
  | .GradedReverseLexicographic =>
    degree a < degree b ∨ (degree a = degree b ∧ grevlexTieLT a b)

def divides {n : Nat} (a b : Power n) : Prop := ∀ i, a i ≤ b i

def sparse {C R : Type} [CommSemiring R] (f : C → R) (n : Nat) :
    List (M × C) → Polynomial n R
  | [] => 0
  | (m, c) :: ts => MvPolynomial.monomial (power n m) (f c) + sparse f n ts

theorem sparse_append {C R : Type} [CommSemiring R] (f : C → R) (n : Nat)
    (left right : List (M × C)) : sparse f n (left ++ right) = sparse f n left + sparse f n right := by
  induction left with
  | nil => simp [sparse]
  | cons head tail ih => rcases head with ⟨m, c⟩; simp [sparse, ih, add_assoc]

/-- The representation is sparse, canonical, and belongs to the specified ring. -/
def canonical {C R : Type} [CommSemiring R] (f : C → R) (validCoeff : C → Prop)
    (n : Nat) (o : Order) (terms : List (M × C)) : Prop :=
  (∀ t ∈ terms, validMonomial n t.1 ∧ validCoeff t.2 ∧ f t.2 ≠ 0) ∧
  terms.Pairwise (fun a b => lt o (power n b.1) (power n a.1))

def zValue (n : Nat) (p : ZS) : Polynomial n ℤ := sparse value n p.terms.val
def qValue (n : Nat) (p : QS) : Polynomial n ℚ := sparse ratValue n p.terms.val

def zRep (n : Nat) (o : Order) (f : Polynomial n ℤ) (p : ZS) : Prop :=
  p.variable_count.val = n ∧ p.order = o ∧ canonical value valid n o p.terms.val ∧ zValue n p = f

def qRep (n : Nat) (o : Order) (f : Polynomial n ℚ) (p : QS) : Prop :=
  p.variable_count.val = n ∧ p.order = o ∧ canonical ratValue Normal n o p.terms.val ∧ qValue n p = f

/-- Partial correctness: resource interruption, machine-size bounds and
exponent overflow are not assertions about the mathematical result. -/
def OnOk {α : Type} (result : Result α) (post : α → Prop) : Prop :=
  ∀ out, result = .ok out → post out

def OnSuccess {α E : Type} (result : Result (core.result.Result α E)) (post : α → Prop) : Prop :=
  ∀ out, result = .ok (.Ok out) → post out

def exponentsSpec (m : M) : Prop :=
  OnOk (monomial.Monomial.impl.exponents m) fun out => out.val = exponents m

def variableCountSpec (m : M) : Prop :=
  OnOk (monomial.Monomial.variable_count m) fun out => out.val = (exponents m).length

def zeroExponentsSpec (n : Usize) : Prop :=
  OnOk (monomial.Monomial.zeros n) fun m => validMonomial n.val m ∧ power n.val m = 0

def totalDegreeSpec (n : Nat) (m : M) : Prop :=
  validMonomial n m →
  OnOk (monomial.Monomial.total_degree m) fun out => out.val = degree (power n m)

def monomialCompareSpec (n : Nat) (o : Order) (a b : M) : Prop :=
  validMonomial n a → validMonomial n b →
  OnOk (monomial.Monomial.compare a b o) (fun result => match result with
    | .lt => lt o (power n a) (power n b)
    | .eq => power n a = power n b
    | .gt => lt o (power n b) (power n a))

def monomialMultiplySpec (n : Nat) (a b : M) : Prop :=
  validMonomial n a → validMonomial n b →
  OnSuccess (monomial.Monomial.multiply a b) fun m =>
    validMonomial n m ∧ power n m = power n a + power n b

def monomialDividesSpec (n : Nat) (a b : M) : Prop :=
  validMonomial n a → validMonomial n b →
  OnOk (monomial.Monomial.divides a b) fun out => out = true ↔ divides (power n a) (power n b)

def monomialDivideSpec (n : Nat) (a b : M) : Prop :=
  validMonomial n a → validMonomial n b →
  OnOk (monomial.Monomial.divide a b) fun out => match out with
    | none => ¬ divides (power n b) (power n a)
    | some m => validMonomial n m ∧ power n m + power n b = power n a

def zAddSpec (n : Nat) (o : Order) (a b : ZS) : Prop :=
  zRep n o (zValue n a) a → zRep n o (zValue n b) b →
  OnSuccess (integer.core.MultivariateIntegerPolynomial.add a b) (zRep n o (zValue n a + zValue n b))

def zSubtractSpec (n : Nat) (o : Order) (a b : ZS) : Prop :=
  zRep n o (zValue n a) a → zRep n o (zValue n b) b →
  OnSuccess (integer.core.MultivariateIntegerPolynomial.subtract a b) (zRep n o (zValue n a - zValue n b))

def zMultiplySpec (n : Nat) (o : Order) (a b : ZS) (run : Exec) : Prop :=
  zRep n o (zValue n a) a → zRep n o (zValue n b) b →
  OnSuccess (integer.core.MultivariateIntegerPolynomial.multiply_schoolbook a b run)
    (zRep n o (zValue n a * zValue n b))

def qAddSpec (n : Nat) (o : Order) (a b : QS) (run : Exec) : Prop :=
  qRep n o (qValue n a) a → qRep n o (qValue n b) b →
  OnSuccess (rational.core.MultivariateRationalPolynomial.add a b run) (qRep n o (qValue n a + qValue n b))

def qSubtractSpec (n : Nat) (o : Order) (a b : QS) (run : Exec) : Prop :=
  qRep n o (qValue n a) a → qRep n o (qValue n b) b →
  OnSuccess (rational.core.MultivariateRationalPolynomial.subtract a b run) (qRep n o (qValue n a - qValue n b))

def qMultiplySpec (n : Nat) (o : Order) (a b : QS) (run : Exec) : Prop :=
  qRep n o (qValue n a) a → qRep n o (qValue n b) b →
  OnSuccess (rational.core.MultivariateRationalPolynomial.multiply_schoolbook a b run)
    (qRep n o (qValue n a * qValue n b))

def zScaleSpec (n : Nat) (o : Order) (a : ZS) (m : M) (c : Z) (run : Exec) : Prop :=
  zRep n o (zValue n a) a → validMonomial n m → valid c →
  OnSuccess (integer.core.MultivariateIntegerPolynomial.multiply_by_term a m c run)
    (zRep n o (zValue n a * MvPolynomial.monomial (power n m) (value c)))

def qScaleSpec (n : Nat) (o : Order) (a : QS) (m : M) (c : Q) (run : Exec) : Prop :=
  qRep n o (qValue n a) a → validMonomial n m → Normal c →
  OnSuccess (rational.core.MultivariateRationalPolynomial.multiply_by_term a m c run)
    (qRep n o (qValue n a * MvPolynomial.monomial (power n m) (ratValue c)))

def leading {n : Nat} {R : Type} [CommSemiring R]
    (o : Order) (p : Polynomial n R) (m : Power n) : Prop :=
  m ∈ p.support ∧ ∀ k ∈ p.support, k = m ∨ lt o k m

/-- A fully reduced remainder, with divisibility of the leading coefficient
required in the integer case and automatic over the rationals. -/
def irreducibleRemainder {n : Nat} {R : Type} [CommSemiring R] (eligible : R → R → Prop)
    (o : Order) (divisors : List (Polynomial n R)) (r : Polynomial n R) : Prop :=
  ∀ m ∈ r.support, ∀ d ∈ divisors, ∀ k, leading o d k →
    ¬ (divides k m ∧ eligible (d.coeff k) (r.coeff m))

def canReduce {n : Nat} {R : Type} [CommRing R] (eligible : R → R → Prop)
    (o : Order) (f : Polynomial n R) (m : Power n) (d : Polynomial n R) : Prop :=
  ∃ k, leading o d k ∧ divides k m ∧ eligible (d.coeff k) (f.coeff m)

/-- The deterministic choice missing from the remainder identity alone:
reduce by the first applicable divisor, otherwise move the leading term to
the remainder. The constructors describe a finite trace over Mathlib
polynomials, without referring to Rust's indices or buffer representation. -/
inductive DivisionTrace {n : Nat} {R : Type} [CommRing R] (eligible : R → R → Prop)
    (o : Order) (ds : List (Polynomial n R)) : Polynomial n R → List (Polynomial n R) → Polynomial n R → Prop
  | done : DivisionTrace eligible o ds 0 (List.replicate ds.length 0) 0
  | reduce (f r : Polynomial n R) (qs : List (Polynomial n R)) (i : Fin ds.length)
      (m k delta : Power n) (c : R) :
      leading o f m → leading o ds[i.val] k →
      (∀ j : Fin ds.length, j < i → ¬ canReduce eligible o f m ds[j.val]) →
      delta + k = m → eligible (ds[i.val].coeff k) (f.coeff m) →
      c * ds[i.val].coeff k = f.coeff m →
      DivisionTrace eligible o ds (f - MvPolynomial.monomial delta c * ds[i.val]) qs r →
      DivisionTrace eligible o ds f (qs.modify i.val (· + MvPolynomial.monomial delta c)) r
  | move (f r : Polynomial n R) (qs : List (Polynomial n R)) (m : Power n) :
      leading o f m → (∀ d ∈ ds, ¬ canReduce eligible o f m d) →
      DivisionTrace eligible o ds (f - MvPolynomial.monomial m (f.coeff m)) qs r →
      DivisionTrace eligible o ds f qs (r + MvPolynomial.monomial m (f.coeff m))

def dividesWithRemainder {n : Nat} {R P : Type} [CommRing R]
    (f : P → Polynomial n R) (rep : P → Prop) (eligible : R → R → Prop) (o : Order)
    (dividend : P) (divisors : List P) (quotients : List P) (remainder : P) : Prop :=
  quotients.length = divisors.length ∧ (∀ q ∈ quotients, rep q) ∧ rep remainder ∧
  f dividend = (quotients.zipWith (fun q d => f q * f d) divisors).sum + f remainder ∧
  irreducibleRemainder eligible o (divisors.map f) (f remainder) ∧
  DivisionTrace eligible o (divisors.map f) (f dividend) (quotients.map f) (f remainder)

def zDivisionSpec (n : Nat) (o : Order) (a : ZS) (ds : Buf ZS) (run : Exec) : Prop :=
  zRep n o (zValue n a) a → (∀ d ∈ ds.val, zRep n o (zValue n d) d ∧ zValue n d ≠ 0) →
  OnSuccess (integer.core.MultivariateIntegerPolynomial.divide_by_list a ds run) fun out =>
    dividesWithRemainder (zValue n) (fun p => zRep n o (zValue n p) p) (· ∣ ·) o a ds.val out.1.val out.2

def qDivisionSpec (n : Nat) (o : Order) (a : QS) (ds : Buf QS) (run : Exec) : Prop :=
  qRep n o (qValue n a) a → (∀ d ∈ ds.val, qRep n o (qValue n d) d ∧ qValue n d ≠ 0) →
  OnSuccess (rational.core.MultivariateRationalPolynomial.divide_by_list a ds run) fun out =>
    dividesWithRemainder (qValue n) (fun p => qRep n o (qValue n p) p) (fun _ _ => True) o a ds.val out.1.val out.2

def zExactDivisionSpec (n : Nat) (o : Order) (a b : ZS) (run : Exec) : Prop :=
  zRep n o (zValue n a) a → zRep n o (zValue n b) b → zValue n b ≠ 0 →
  OnOk (integer.core.MultivariateIntegerPolynomial.divide_exact a b run) fun out => match out with
    | .Ok q => zRep n o (zValue n q) q ∧ zValue n a = zValue n q * zValue n b
    | .Err .NotDivisible => ¬ (zValue n b ∣ zValue n a)
    | .Err .ExponentOverflow | .Err (.Interrupted _) => True
    | .Err _ => False

def qExactDivisionSpec (n : Nat) (o : Order) (a b : QS) (run : Exec) : Prop :=
  qRep n o (qValue n a) a → qRep n o (qValue n b) b → qValue n b ≠ 0 →
  OnOk (rational.core.MultivariateRationalPolynomial.divide_exact a b run) fun out => match out with
    | .Ok q => qRep n o (qValue n q) q ∧ qValue n a = qValue n q * qValue n b
    | .Err .NotDivisible => ¬ (qValue n b ∣ qValue n a)
    | .Err .ExponentOverflow | .Err (.Interrupted _) => True
    | .Err _ => False

/-- On a heap monomial the extracted accessor returns exactly the stored
exponents, i.e. the list used by the specification. -/
theorem heapExponents (xs : Vec U32) : exponentsSpec ⟨.Heap xs⟩ := by
  simp [exponentsSpec, OnOk, monomial.Monomial.impl.exponents, exponents, alloc.vec.Vec.deref,
    alloc.vec.Vec.val]

theorem heapVariableCount (xs : Vec U32) : variableCountSpec ⟨.Heap xs⟩ := by
  simp [variableCountSpec, OnOk, monomial.Monomial.variable_count,
    monomial.Monomial.impl.exponents, exponents, alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.len]

/-- Adding two empty integer polynomials produces the canonical zero in
that ring, for all three orders and all arities. -/
theorem zAddEmpty (n : Usize) (o : Order) :
    integer.core.MultivariateIntegerPolynomial.add ⟨n, o, alloc.vec.Vec.new _⟩ ⟨n, o, alloc.vec.Vec.new _⟩ =
      .ok (.Ok ⟨n, o, alloc.vec.Vec.new _⟩) := by
  have addZero : (0#usize + 0#usize : Result Usize) = ok 0#usize := by
    simp [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, show (Add.add 0 0 : Nat) = 0 from rfl]
  have emptyLen : (alloc.vec.Vec.new (M × Z)).deref.len = 0#usize := rfl
  cases o <;>
    simp [integer.core.MultivariateIntegerPolynomial.add,
      integer.core.MultivariateIntegerPolynomial.check_ring,
      monomial.MonomialOrder.Insts.CoreCmpPartialEqMonomialOrder.eq,
      integer.core.MultivariateIntegerPolynomial.with_terms, integer.core.merge,
      integer.core.merge_loop, core.result.Result.Insts.CoreOpsTry.branch]
  all_goals
    simp only [emptyLen, addZero, alloc.vec.Vec.with_capacity]
    rw [Aeneas.Std.loop]
    simp [integer.core.merge_loop.body, emptyLen]

end

end Cedar.Verified.Poly.Multivariate
