module
public import Verin.Verified.Checking.Binary
import all Verin.Verified.Checking.Gaussian
public section
open Aeneas Std Result verin_arithmetic rational
open verin_checking.core.gaussian verin_checking.core.closed
namespace Verin.Verified.Checking
open Poly (Exec)
open Returned

/-- Sound for every interpretation of the opaque atoms, including partial ones.
    Unknown and an interrupted evaluation carry no semantic information. -/
theorem eval_sound {env : Environment} {lits : Aeneas.Std.Slice Rational} (table : Table env lits)
    (run : Exec) (e : ClosedKind) (valid : Valid e) {z} (h : eval e lits run = ok (.Ok z)) :
    Sound (source env e) z := by
  induction e generalizing z with
  | Literal i =>
    rw [eval] at h
    split at h
    · rename_i hi
      have bound : i.val < lits.val.length := by scalar_tac
      obtain ⟨n,v⟩ := table i bound
      simp [Slice.index_usize,Slice.getElem?_Usize_eq,bound,ratClone,real_mk] at h
      subst z
      refine ⟨⟨n,zero_normal.1⟩,?_⟩
      simp [source,real_cast (⟨_,zeroQ⟩ : Gaussian) zeroQ_v,v]
    · simp at h; subst z; trivial
  | Atom => rw [eval] at h; simp at h; subst z; trivial
  | Boolean => rw [eval] at h; simp at h; subst z; rfl
  | Undefined => rw [eval] at h; simp at h; subst z; rfl
  | Binary op a b ia ib =>
    rw [eval] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    obtain ⟨x,hx,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    simp at h
    obtain ⟨y,hy,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    simp at h
    exact binarySound op valid.1 (ia valid.2.1 hx) (ib valid.2.2 hy) run h
  | Select c a b ic ia ib =>
    rw [eval] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    obtain ⟨t,ht,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    have test := ic valid.1 ht
    cases t with
    | Boolean p =>
      have eq : source env c = .test (p = true) := test
      cases p <;> simp [source,eq] <;> simp at h
      · exact ib valid.2.2 h
      · exact ia valid.2.1 h
    | Undefined =>
      simp at h; subst z
      simp [Sound,source,show source env c = .undefined from test]
    | _ => simp at h; subst z; trivial

/-- Exact seed only; this is not a theorem about convergence of the jets. -/
theorem sineCosineOk (x : Gaussian) (hx : Canonical x) :
    sine_cosine x = ok none ∨ ∃ s c, sine_cosine x = ok (some (s,c)) ∧
      Canonical s ∧ Canonical c ∧ denote s = Complex.sin (denote x) ∧ denote c = Complex.cos (denote x) := by
  simp only [sine_cosine,zeroEq x hx,bind_ok,decide_eq_true_eq,zero_mk,one_mk]
  split
  · rename_i hz
    exact Or.inr ⟨_,_,rfl,⟨gZero_b.1.1,gZero_b.2.1⟩,⟨gOne_b.1.1,gOne_b.2.1⟩,
      by simp [hz,gZero_v],by simp [hz,gOne_v]⟩
  · exact Or.inl rfl
