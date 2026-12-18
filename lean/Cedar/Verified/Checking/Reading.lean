module
public import Cedar.Verified.Checking.Reading.Powers
import all Cedar.Verified.Checking.Gaussian

public section

open cedar_checking.core.reading (Fraction)
open Aeneas Std Result WP cedar_arithmetic integer rational
open cedar_checking.core.gaussian cedar_checking.core.closed
open cedar_checking.core.reading (ReadingAlgebra whole)
namespace Cedar.Verified.Checking.Reading
open Poly (Exec)
open Returned

private theorem int_narrow (z : Integer) : Integer.to_i64 z ⦃ r => ∀ i, r = some i → i.val = value z ⦄ := by
  rcases z with ⟨i|b⟩ <;> simp [Integer.to_i64, value]

private theorem integer_ok {env : Environment} {lits : Aeneas.Std.Slice Rational}
    (table : Table env lits) (e : ClosedKind) {n : I64} (h : cedar_checking.core.reading.integer e lits = ok (some n)) :
    ∃ i, e = .Literal i ∧ env.literal i = (n.val : ℂ) := by
  cases e <;> simp only [cedar_checking.core.reading.integer] at h <;> simp at h
  rename_i i
  refine ⟨i, rfl, ?_⟩
  split at h
  · simp at h
  rename_i hi
  have bound : i.val < lits.val.length := by scalar_tac
  obtain ⟨_, vl⟩ := table i bound
  simp [Slice.index_usize, Slice.getElem?_Usize_eq, bound,
    Rational.impl.denominator, Rational.impl.numerator] at h
  obtain ⟨q, hq, h⟩ := splitBind h
  cases q with
  | none => simp at h
  | some d =>
    simp only [] at h
    split at h
    · have ed := post (int_narrow _) hq (1#i64) rfl
      have en := post (int_narrow _) h n rfl
      rw [← vl, ratValue, ← ed, ← en]
      norm_num
    · simp_all

variable {A P : Type} {ops : ReadingAlgebra A P} {a : A} {env : Environment}
  {v : P → ℂ} (spec : AlgebraSpec ops a env v)

/-- The stronger compositional form of `reading_spec`, retaining the
    checker tree's exact partial meaning (including `undefined`). -/
theorem read_ok {lits : Aeneas.Std.Slice Rational} (table : Table env lits)
    (e : ClosedKind) (valid : Valid e) (run : Exec) {out : Fraction P}
    (h : cedar_checking.core.reading.read ops a e lits run = ok (.Ok (some out))) :
    wellFormed spec out ∧ source env e = fractionMeaning v (atomsDefined env e) out := by
  induction e generalizing out with
  | Literal i =>
    rw [cedar_checking.core.reading.read.eq_def] at h
    simp only [] at h
    split at h
    · have bound : i.val < lits.val.length := by scalar_tac
      obtain ⟨nr, er⟩ := table i bound
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, bound, ratClone, real_mk] at h
      obtain ⟨p, hp, h⟩ := splitBind h
      obtain ⟨f, hf, h⟩ := splitBind h
      simp at h; subst out
      obtain ⟨vp, ep⟩ := spec.constant ⟨nr, zero_normal.1⟩ hp
      obtain ⟨wf, val⟩ := whole_ok spec vp True hf
      refine ⟨wf, ?_⟩
      change Meaning.number (env.literal i : ℂ) = fractionMeaning v True f
      rw [val, ep, real_cast _ zeroQ_v, er]
      simp [present]
    · simp at h
  | Atom i =>
    rw [cedar_checking.core.reading.read] at h
    obtain ⟨opt, hp, h⟩ := splitBind h
    cases opt with
    | none => simp at h
    | some p =>
      obtain ⟨f, hf, h⟩ := splitBind h
      simp at h; subst out
      obtain ⟨vp, ep⟩ := spec.atom hp
      obtain ⟨wf, val⟩ := whole_ok spec vp (atomsDefined env (.Atom i)) hf
      refine ⟨wf, ?_⟩
      rw [val, ep]
      cases ea : env.atom i <;> simp [source, atomsDefined, ea, atomValue, present]
  | Undefined => rw [cedar_checking.core.reading.read] at h; simp at h
  | Boolean => rw [cedar_checking.core.reading.read] at h; simp at h
  | Select => rw [cedar_checking.core.reading.read] at h; simp at h
  | Binary op l r il ir =>
    cases op with
    | Add =>
      rw [cedar_checking.core.reading.read] at h
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
      checking_some x, hx from h
      simp at h
      checking_some y, hy from h
      simp at h
      obtain ⟨xl, el⟩ := il valid.2.1 hx
      obtain ⟨yr, er⟩ := ir valid.2.2 hy
      obtain ⟨wf, val⟩ := sum_ok spec xl yr (atomsDefined env l) (atomsDefined env r) run h
      exact ⟨wf, by rw [source, el, er, atomsDefined, val]⟩
    | Multiply =>
      rw [cedar_checking.core.reading.read] at h
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
      checking_some x, hx from h
      simp at h
      checking_some y, hy from h
      simp at h
      obtain ⟨xl, el⟩ := il valid.2.1 hx
      obtain ⟨yr, er⟩ := ir valid.2.2 hy
      obtain ⟨wf, val⟩ := product_ok spec xl yr (atomsDefined env l) (atomsDefined env r) run h
      exact ⟨wf, by rw [source, el, er, atomsDefined, val]⟩
    | Compare => rw [cedar_checking.core.reading.read] at h; simp at h
    | Power root =>
      rw [cedar_checking.core.reading.read.eq_def] at h
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
      obtain ⟨i, hi, h⟩ := splitBind h
      cases i with
      | some n =>
        simp only [] at h
        checking_some x, hx from h
        simp at h
        obtain ⟨xl, el⟩ := il valid.2.1 hx
        obtain ⟨wf, val⟩ := raised_ok spec xl root (atomsDefined env l) n run h
        obtain ⟨tl, rfl, ev⟩ := integer_ok table r hi
        refine ⟨wf, ?_⟩
        change combine (.Power root) (source env l) (.number (env.literal tl : ℂ)) =
          fractionMeaning v (atomsDefined env l ∧ True) out
        rw [el, ev, and_true]
        exact val.symm
      | none =>
        cases l with
        | Literal i =>
          cases r with
          | Literal j =>
            simp only [] at h
            checking_return exact, he from h
            simp at h
            cases exact with
            | Number g =>
              simp only [] at h
              obtain ⟨p, hp, h⟩ := splitBind h
              obtain ⟨f, hf, h⟩ := splitBind h
              simp at h; subst out
              obtain ⟨vc, ec⟩ := eval_sound table run (.Binary (.Power root) (.Literal i) (.Literal j)) valid he
              obtain ⟨vp, ep⟩ := spec.constant vc hp
              obtain ⟨wf, val⟩ := whole_ok spec vp (True ∧ True) hf
              refine ⟨wf, ?_⟩
              rw [ec]
              change Meaning.number (denote g) = fractionMeaning v (True ∧ True) f
              simpa [ep, present] using val.symm
            | _ => simp at h
          | _ => simp at h
        | _ => simp at h

/-- A successful reading gives a quotient exactly on the original domain;
    each obstruction and the denominator are nonzero *polynomials*. No
    claim is made on a decline or an interrupted evaluation. -/
theorem reading_spec {lits : Aeneas.Std.Slice Rational} (table : Table env lits)
    (e : ClosedKind) (valid : Valid e) (run : Exec) {out : Fraction P}
    (h : cedar_checking.core.reading.read ops a e lits run = ok (.Ok (some out))) :
    wellFormed spec out ∧
      (sourceDenotation env e ≠ none ↔ atomsDefined env e ∧ v out.denominator ≠ 0 ∧ holds v out.restrictions) ∧
      (atomsDefined env e ∧ v out.denominator ≠ 0 ∧ holds v out.restrictions →
        sourceDenotation env e = some (v out.numerator / v out.denominator)) := by
  obtain ⟨wf, val⟩ := read_ok spec table e valid run h
  simp only [sourceDenotation, val, fractionMeaning, present_numeric]
  exact ⟨wf, by tauto, fun hh => present_numeric_value _ (by tauto)⟩

end Cedar.Verified.Checking.Reading
