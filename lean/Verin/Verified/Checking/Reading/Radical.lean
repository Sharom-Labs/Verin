module
public import Verin.Verified.Checking.Reading.Interface
import all Verin.Verified.Checking.Gaussian
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public noncomputable section
open Aeneas Std Result WP verin_arithmetic
open verin_checking.core.gaussian verin_checking.core.reading verin_checking.core.radical
open scoped BigOperators
namespace Verin.Verified.Checking.Reading
open Poly (Exec)
open Returned

/-- Stage 3a must show that a coefficient's shift multiplies its value by
    the corresponding atom power and Gaussian factor. -/
def ShiftSpec {A P : Type} (ops : RadicalAlgebra A P) (a : A) (env : Environment)
    (v : P → ℂ) (s : AlgebraSpec ops.readingReadingAlgebraInst a env v) : Prop :=
  ∀ {p g i k run z}, s.valid p → Canonical g → ops.scaled_shift a p g i k run = ok (.Ok z) →
    s.valid z ∧ v z = v p * denote g * atomValue env i ^ k.val

/-- Evaluation of the part of the coefficient list already visited. -/
def polynomialValue {P : Type} (v : P → ℂ) (coeffs : Aeneas.Std.Slice P) (x : ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range n, (coeffs.val[i]?.map v).getD 0 * x ^ i

private theorem addOk {ty : UScalarTy} {x y z : UScalar ty}
    (h : (x + y : Result (UScalar ty)) = ok z) : z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  exact e.2.1

private theorem value_succ {P : Type} (v : P → ℂ) (c : Aeneas.Std.Slice P) (x : ℂ) (i : Nat)
    (bound : i < c.val.length) : polynomialValue v c x (i+1) =
      polynomialValue v c x i + v c.val[i] * x^i := by
  simp [polynomialValue, Finset.sum_range_succ, List.getElem?_eq_getElem bound]

/-- Constant principal radicals satisfy the relation on the cut as well. -/
theorem principal_relation (a : ℂ) {d : ℕ} (positive : d ≠ 0) :
    (a ^ ((d : ℂ)⁻¹)) ^ d = a := Complex.cpow_nat_inv_pow a positive

variable {A P : Type} {ops : RadicalAlgebra A P} {a : A} {env : Environment} {v : P → ℂ}
  (s : AlgebraSpec ops.readingReadingAlgebraInst a env v)

/-- Reduction preserves the value of the input coefficient expansion under
    precisely the supplied radical relation. It does not select a root. -/
theorem radical_spec (shift : ShiftSpec ops a env v s) (coeffs : Aeneas.Std.Slice P) (j : Usize) (d : U32) (g : Gaussian)
    (vg : Canonical g) (rel : atomValue env j ^ d.val = denote g)
    (coeffValid : ∀ i (hi : i < coeffs.val.length), s.valid coeffs.val[i]) (run : Exec)
    {out : P} (h : reduce ops a coeffs j d g run = ok (.Ok (some out))) :
    s.valid out ∧ v out = polynomialValue v coeffs (atomValue env j) coeffs.val.length := by
  simp only [reduce, zero_mk, one_mk] at h
  split at h
  · simp at h
  split at h
  · simp at h
  simp only [bind_ok, reduce_loop] at h
  obtain ⟨zero, hz, h⟩ := splitBind h
  obtain ⟨vz, ez⟩ := s.constant ⟨gZero_b.1.1, gZero_b.2.1⟩ hz
  let x := atomValue env j
  let Inv (p : P × Gaussian × U32 × Usize) :=
    s.valid p.1 ∧ Canonical p.2.1 ∧ p.2.2.2.val ≤ coeffs.val.length ∧
    v p.1 = polynomialValue v coeffs x p.2.2.2.val ∧
    denote p.2.1 * x ^ p.2.2.1.val = x ^ p.2.2.2.val
  have initial : Inv (zero, gOne, 0#u32, 0#usize) := by
    refine ⟨vz, ⟨gOne_b.1.1, gOne_b.2.1⟩, ?_, ?_, ?_⟩
    · scalar_tac
    · simpa [Inv, polynomialValue, gZero_v] using ez
    · simp [x, gOne_v]
  refine loopOk (fun p => reduce_loop.body ops a coeffs j d g run p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p r => r = .Ok (some out) → Inv p → _)
    ?_ ?_ _ _ h rfl initial
  · rintro ⟨prev,f,k,i⟩ _ hd rfl ⟨vp,vf,ib,ev,ef⟩
    simp only [reduce_loop.body, core.result.Result.Insts.CoreOpsTry.branch] at hd
    split at hd
    · rename_i hi
      have bound : i.val < coeffs.val.length := by scalar_tac
      have idx : Slice.index_usize coeffs i = ok coeffs.val[i.val] := by
        simp [Slice.index_usize, Slice.getElem?_Usize_eq, bound]
      simp only [idx, bind_ok] at hd
      split at hd
      · obtain ⟨r, _, hd⟩ := splitBind hd
        cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hd
        obtain ⟨r, _, hd⟩ := splitBind hd
        cases r <;> simp at hd
        obtain ⟨r, _, hd⟩ := splitBind hd
        cases r <;> simp at hd
        obtain ⟨_, _, hd⟩ := splitBind hd
        obtain ⟨_, _, hd⟩ := splitBind hd
        simp at hd
      · obtain ⟨r, _, hd⟩ := splitBind hd
        cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hd
        obtain ⟨r, _, hd⟩ := splitBind hd
        cases r <;> simp at hd
        obtain ⟨_, _, hd⟩ := splitBind hd
        obtain ⟨_, _, hd⟩ := splitBind hd
        simp at hd
    · rename_i hi
      simp at hd; subst out
      have eq : i.val = coeffs.val.length := by dsimp at ib; scalar_tac
      exact ⟨vp, by simpa [eq] using ev⟩
  · rintro ⟨prev,f,k,i⟩ ⟨next,f',k',i'⟩ _ hc ih rfl ⟨vp,vf,ib,ev,ef⟩
    apply ih rfl
    simp only [reduce_loop.body, core.result.Result.Insts.CoreOpsTry.branch] at hc
    split at hc
    · rename_i hi
      have bound : i.val < coeffs.val.length := by scalar_tac
      have idx : Slice.index_usize coeffs i = ok coeffs.val[i.val] := by
        simp [Slice.index_usize, Slice.getElem?_Usize_eq, bound]
      simp only [idx, bind_ok] at hc
      have advance (factor : Gaussian) (residue : U32) (valid : Canonical factor)
          (term : denote factor * x^residue.val = x^i.val)
          (hstep : (do
              let r ← ops.scaled_shift a coeffs.val[i.val] factor j residue run
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf with
              | .Continue z => do
                let t ← ops.readingReadingAlgebraInst.sum a prev z run
                let cf ← core.result.Result.Insts.CoreOpsTry.branch t
                match cf with
                | .Continue y => do
                  let k₂ ← residue + 1#u32
                  let i₂ ← i + 1#usize
                  ok (.cont (y, factor, k₂, i₂))
                | .Break e => do
                  let er ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    (Option P) (core.convert.FromSame error.ArithmeticError) e
                  ok (.done er)
              | .Break e => do
                let er ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  (Option P) (core.convert.FromSame error.ArithmeticError) e
                ok (.done er) : Result (ControlFlow
                    (P × Gaussian × U32 × Usize) (core.result.Result (Option P) error.ArithmeticError))) =
                ok (.cont (next,f',k',i'))) :
          Inv (next,f',k',i') := by
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hstep
        obtain ⟨r, hr, hstep⟩ := splitBind hstep
        cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hstep
        obtain ⟨r, hr', hstep⟩ := splitBind hstep
        cases r <;> simp at hstep
        obtain ⟨k₂, hk, hstep⟩ := splitBind hstep
        obtain ⟨i₂, hi₂, hstep⟩ := splitBind hstep
        simp at hstep; obtain ⟨rfl,rfl,rfl,rfl⟩ := hstep
        have ks : k₂.val = residue.val + 1 := by simpa using addOk hk
        have is : i₂.val = i.val + 1 := by simpa using addOk hi₂
        obtain ⟨vt, et⟩ := shift (coeffValid i.val bound) valid hr
        obtain ⟨vs, es⟩ := s.sum vp vt hr'
        refine ⟨vs, valid, by dsimp; omega, ?_, ?_⟩
        · dsimp at ev ⊢
          rw [is, value_succ _ _ _ _ bound, es, ev, et, mul_assoc, term]
        · dsimp
          rw [ks, is, pow_succ, pow_succ, ← mul_assoc, term]
      split at hc
      · rename_i eq
        subst k
        obtain ⟨r, hm, hc⟩ := splitBind hc
        cases r with
        | Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hc
        | Ok factor =>
          simp only [bind_ok] at hc
          obtain ⟨vg', eg'⟩ := mulOk vf vg run hm
          exact advance factor 0#u32 vg' (by simpa [x, eg', ← rel] using ef) hc
      · exact advance _ _ vf ef hc
    · simp at hc

end Verin.Verified.Checking.Reading
