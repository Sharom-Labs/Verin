module
public import Cedar.Verified.Checking.Euler.Linear
import all Cedar.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.euler cedar_checking.core.identity
open cedar_checking.core.gaussian
namespace Cedar.Verified.Checking.Euler
open Poly (Exec)
open Returned Claim
variable {w : Usize} {run : Exec} {ρ : ℕ → ℂ} {d : Gaussian}
open Reading (wellFormed fractionMeaning present)
abbrev Output := cedar_checking.core.euler.Reading

structure Reads (w : Usize) (env : Environment) (out : Output) (m : Meaning) : Prop where
  wf : wellFormed (algebra w env) out.f
  unit : GoodPair w out.unit
  nz : evalPair w env out.unit ≠ 0
  eq : fractionMeaning (evalPair w env) True out.f = m

variable {env : Environment} {a b u : GaussianPolynomial} {out : Output} {m : Meaning}

theorem fraction_ok (ha : GoodPair w a) (hb : GoodPair w b) (hu : GoodPair w u)
    (nz : evalPair w env u ≠ 0) (h : fraction a b u = ok (.Ok out))
    (eq : present (evalPair w env b ≠ 0) (evalPair w env a / evalPair w env b) = m) :
    Reads w env out m := by
  simp only [fraction,Identity.pairZero hb,bind_ok,decide_eq_true_eq] at h
  split at h
  · simp at h
  rename_i ne; simp at h; subst out
  exact ⟨⟨ha,⟨hb,ne⟩,trivial⟩,hu,nz,by simpa [fractionMeaning] using eq⟩

theorem sum_ok {c : GaussianPolynomial} (ha : GoodPair w a) (hb : GoodPair w b)
    (h : GaussianPolynomial.add a b run = ok (.Ok c)) : GoodPair w c ∧
    evalPair w env c = evalPair w env a + evalPair w env b := by
  have r := Identity.add ha hb h
  exact ⟨r.1,by rw [evalPair,r.2,map_add];rfl⟩

theorem diff_ok {c : GaussianPolynomial} (ha : GoodPair w a) (hb : GoodPair w b)
    (h : GaussianPolynomial.subtract a b run = ok (.Ok c)) : GoodPair w c ∧
    evalPair w env c = evalPair w env a - evalPair w env b := by
  have r := Identity.subtract ha hb h
  exact ⟨r.1,by rw [evalPair,r.2,map_sub];rfl⟩

def imag : Gaussian := ⟨⟨⟨.Small 0#i64⟩,⟨.Small 1#i64⟩⟩,⟨⟨.Small 1#i64⟩,⟨.Small 1#i64⟩⟩⟩
theorem imag_ok : Canonical imag := ⟨zero_normal.1,oneQ_b.1⟩
theorem imag_mk : Gaussian.UNIT = ok imag := by
  simp [Gaussian.UNIT,imag,cedar_arithmetic.rational.Rational.ONE,rat_zero,
    cedar_arithmetic.integer.Integer.ONE,cedar_arithmetic.integer.Integer.small]
theorem imag_v : denote imag = Complex.I := by apply Complex.ext <;> simp [denote,imag,ratValue,value]

def waveValue (z : ℂ) : Wave → Meaning
  | .Exp => .number (Complex.exp z)
  | .Sin => .number (Complex.sin z)
  | .Cos => .number (Complex.cos z)
  | .Tan => present (Complex.cos z ≠ 0) (Complex.tan z)
  | .Sinh => .number (Complex.sinh z)
  | .Cosh => .number (Complex.cosh z)
  | .Tanh => present (Complex.cosh z ≠ 0) (Complex.tanh z)
