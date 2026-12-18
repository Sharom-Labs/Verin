module
public import Cedar.Verified.Checking.Isolation.Variations
import all Cedar.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.solutions cedar_checking.core.closed
open cedar_checking.core.gaussian cedar_checking.core.identity
open cedar_arithmetic.rational Polynomial
namespace Cedar.Verified.Checking.Isolation
open Returned Claim Solutions
variable {env : Environment} {run : Poly.Exec} {lits : LitTable}
open cedar_checking.core.isolation

abbrev Box := cedar_checking.core.isolation.Interval
def NormalBox (a : Box) := Normal a.lo ∧ Normal a.hi
def In (a : Box) (x : ℝ) := x ∈ Set.Icc (val a.lo) (val a.hi)
def Strict (a : Box) (x : ℝ) := In a x ∧
  (val a.lo < val a.hi → val a.lo < x ∧ x < val a.hi)
variable {a b : Box} {p : Coeffs} {c : S} {x y : Rational}

theorem less_sound (nx : Normal x) (ny : Normal y) {v : Bool}
    (h : less x y run = ok (.Ok v)) : v = true ↔ val x < val y := by
  simp only [less,core.result.Result.Insts.CoreOpsTry.branch] at h
  rational_return z,hz from h
  obtain ⟨nz,ez⟩ := qDifferenceHolds run _ _ z nx ny hz
  simp [Rational.impl.numerator,ratNeg _ nz,ez,sub_neg] at h
  subst v; simp [val]

/-- The extracted derivative must be the *second* entry. -/
theorem starts {o : H} {q : GaussianPolynomial}
    (spec : HornerSpec env true (polynomial env p) o)
    (tail : Tail env (realPoly env p) c q)
    (eq : cert.equal run o.d q = ok true) :
    Cedar.Theory.Sturm.Chain (realPoly env p) (derivative (realPoly env p))
      (realPoly env p :: polys env c) := by
  have first : derivative (realPoly env p) = front env c := by
    apply Polynomial.funext; intro x
    have h := (concrete (atRoot env x) run).equal spec.vd tail.good eq
    change evalPair _ _ o.d = evalPair _ _ q at h
    rw [(spec.values x).2.1,tail.value x,← complexify,derivative_map,lift_eval] at h
    exact Complex.ofReal_injective h
  rw [first]; exact tail.chain

structure Singleton (p : ℝ[X]) (a : Box) : Prop where
  unique : ∃! x, In a x ∧ p.eval x = 0
  strict : ∀ x, In a x → p.eval x = 0 → Strict a x

set_option maxHeartbeats 1200000 in
theorem isolate_sound (table : Table env lits) (na : NormalBox a)
    (h : isolate p c a lits run = ok (.Ok true)) : Singleton (realPoly env p) a := by
  simp only [isolate,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨eq,he,h⟩ := splitBind h
  cases eq with
  | true =>
    simp only [ite_true] at h
    pair_return y,hy from h
    obtain ⟨ny,ey⟩ := at_sound table na.1 hy
    simp [isZero y ny] at h
    have ab : val a.lo = val a.hi := by
      unfold val; exact_mod_cast (post (rational_eq_spec _ _ na.1 na.2) he).mp rfl
    refine ⟨Cedar.Rules.realRootIsolationCertificate _ _ _ (.inl ⟨ab,?_⟩),?_⟩
    · rw [← ey]; simp [val,h]
    · intro x hx _; exact ⟨hx,fun h' => (h'.ne ab).elim⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false] at h
    pair_return lt,hl from h
    cases lt <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h
    · simp at h
    pair_return o,ho from h
    pair_return q,hq from h
    obtain ⟨yes,hd,h⟩ := splitBind h
    cases yes <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h
    · simp at h
    pair_return m,hm from h
    pair_return n,hn from h
    obtain ⟨k,hk,h⟩ := splitBind h
    simp at h; subst m
    have spec := horner_sound table ho
    have chain := starts spec (sequence_sound table spec hq) hd
    obtain ⟨nl,el⟩ := endpoint_sound table na.1 hm
    obtain ⟨nr,er⟩ := endpoint_sound table na.2 hn
    have ab := (less_sound na.1 na.2 hl).mp rfl
    refine ⟨Cedar.Rules.realRootIsolationCertificate _ _ _ (.inr ⟨ab,nl,nr,_,chain,?_⟩),?_⟩
    · rw [el,er,Dense.plus hk]; simp
    · intro x hx hz
      exact ⟨hx,fun _ => ⟨hx.1.lt_of_ne (by rintro rfl; contradiction),
        hx.2.lt_of_ne (by rintro rfl; contradiction)⟩⟩
