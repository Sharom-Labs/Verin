module
import Cedar.Verified.Poly.ModProduct
open Aeneas Std Result WP Polynomial cedar_polynomials.univariate
namespace Cedar.Verified.Poly

private def two : Z := ⟨.Small 2#i64⟩
private def dividend : ZP := ⟨.from [z1,z0,z1] (by simp; scalar_tac)⟩
private def linear (a : Z) : ZP := ⟨.from [z1,a] (by simp; scalar_tac)⟩

private theorem fd : Fits (ZB 1) dividend.coefficients.val := by
  simp [dividend,Fits]; intro i hi; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> exact ⟨trivial,by simp [limbs]⟩

private theorem td : trimmed value dividend.coefficients.val := by simp [trimmed,dividend,value]

private theorem fl (a : Z) (h : ZB 1 a) : Fits (ZB 1) (linear a).coefficients.val := by
  simp [linear,Fits]; intro i hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact ⟨trivial,by simp [limbs]⟩
  · exact h

private theorem space (n : Nat) (h : n ≤ 100) : workspace n := by
  unfold workspace; constructor <;> scalar_tac

-- (1 + X²)(1 + X) exercises a skipped row as well as the public dispatcher.
example (run : Exec) (hr : ready (some run)) :
    integer.arithmetic.IntegerPolynomial.multiply dividend (linear z1) run
      ⦃ success (zRep ((1+X^2)*(1+X))) ⦄ := by
  have p := zMultiply _ _ fd (fl z1 ⟨trivial,by decide⟩) (space _ (by simp [dividend,rowCost]))
    (by simp [dividend,linear]; scalar_tac) run hr (by simp [dividend,linear])
  simpa [zVal,dense,part,atD,dividend,linear,value] using p

-- Both pivot positions are visited. In the second example the scaling
-- factor is 2², not 2, and the leading coefficient is not a unit.
example (run : Exec) (hr : ready (some run)) :
    integer.division.IntegerPolynomial.divide_with_remainder dividend (linear z1) run
      ⦃ success (DividesWith zValid zVal (zVal dividend) (zVal (linear z1))) ⦄ := by
  have top := topTerm (f := value) (xs := (linear z1).coefficients.val) (d := 1)
    (by simp [trimmed,linear,value]) (by simp [linear])
  have nz : zVal (linear z1) ≠ 0 := by intro e; have := top.1; change (zVal _).degree = _ at this; simp [e] at this
  simpa [nz] using zDivide _ _ fd (fl z1 ⟨trivial,by decide⟩) td (by simp [trimmed,linear,value])
    (Or.inl (by rw [zVal,top.2]; rfl)) (space _ (by simp [dividend,linear,pivots,allowance,budget])) run hr

example (run : Exec) (hr : ready (some run)) :
    integer.division.IntegerPolynomial.pseudo_divide dividend (linear two) run
      ⦃ success (DividesWith zValid zVal (C (2 : ℤ)^2 * zVal dividend) (zVal (linear two))) ⦄ := by
  have top := topTerm (f := value) (xs := (linear two).coefficients.val) (d := 1)
    (by simp [trimmed,linear,two,value]) (by simp [linear])
  have nz : zVal (linear two) ≠ 0 := by intro e; have := top.1; change (zVal _).degree = _ at this; simp [e] at this
  have lc : (zVal (linear two)).leadingCoeff = 2 := by rw [zVal,top.2]; rfl
  have len : pivots dividend.coefficients.val.length (linear two).coefficients.val.length = 2 := by simp [pivots,dividend,linear]
  simpa [nz,lc,len] using pseudoDivide _ _ fd (fl two ⟨trivial,by decide⟩) td (by simp [trimmed,linear,two,value])
    (space _ (by rw [len]; decide)) run hr

private def qt : Q := ⟨two,z1⟩
private def lineQ (a : Q) : QP := ⟨.from [q1,a] (by simp; scalar_tac)⟩
private theorem qf (a : Q) (h : QB 1 a) : Fits (QB 1) (lineQ a).coefficients.val := by
  simp [lineQ,Fits]; intro i hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact ⟨qOne.1,show width q1 ≤ 1 by decide⟩
  · exact h

-- The quotient of (1 + X) by (1 + 2X) has a nonintegral coefficient.
example (run : Exec) (hr : ready (some run)) :
    rational.division.RationalPolynomial.divide_with_remainder (lineQ q1) (lineQ qt) run
      ⦃ success (DividesWith qValid qVal (qVal (lineQ q1)) (qVal (lineQ qt))) ⦄ := by
  have h : QB 1 qt := ⟨(from_integer_normal two trivial).1,by decide⟩
  have e : ratValue qt = 2 := by simp [qt,two,ratValue,value]
  have t : trimmed ratValue (lineQ qt).coefficients.val := by simp [trimmed,lineQ,e]
  have nz : qVal (lineQ qt) ≠ 0 := by
    have d := (topTerm (d := 1) t (by simp [lineQ])).1
    change (qVal _).degree = _ at d; intro eq; simp [eq] at d
  simpa [nz] using qDivide _ _ (qf q1 ⟨qOne.1,by decide⟩) (qf qt h) (by simp [trimmed,lineQ,qOne.2]) t
    (space _ (by simp [lineQ,pivots,allowance,budget])) run hr

-- The middle diagonal contains two (2^64-2)² products, too large to
-- accumulate without the conditional reduction.
private def wide : M := ⟨18446744073709551615#u64⟩
private def pair : MP := ⟨wide,.from [18446744073709551614#u64,18446744073709551614#u64] (by simp; scalar_tac)⟩
example (run : Exec) (hr : ready (some run)) : modular.arithmetic.ModularPolynomial.multiply pair pair run
    ⦃ success (mRep wide (mVal wide pair * mVal wide pair)) ⦄ :=
  mMultiply _ _ wide (by decide) rfl rfl (by simp [pair]; scalar_tac) (by simp [pair]; scalar_tac) run hr

end Cedar.Verified.Poly
