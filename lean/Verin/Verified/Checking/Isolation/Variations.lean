module
public import Verin.Verified.Checking.Isolation.Sequence
import all Verin.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.solutions verin_checking.core.closed
open verin_checking.core.gaussian verin_checking.core.identity
open verin_arithmetic.rational Polynomial
namespace Verin.Verified.Checking.Isolation
open Returned Claim Solutions
variable {env : Environment} {run : Poly.Exec} {lits : LitTable}
open verin_checking.core.isolation
open SignType verin_arithmetic

macro "rational_return " x:ident "," hx:ident " from " h:ident : tactic =>
  `(tactic| (obtain ⟨$x,$hx,$h⟩ := passed $h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,error.ArithmeticError.Insts.CoreConvertFromInterrupt.from]); simp only [bind_ok] at $h:ident))

abbrev val (x : Rational) : ℝ := ratValue x
variable {x y : Rational} {n : Usize} {p : Coeffs} {c : S}

theorem at_sound (table : Table env lits) (nx : Normal x)
    (h : verin_checking.core.isolation.«at» p x lits run = ok (.Ok y)) :
    Normal y ∧ val y = (realPoly env p).eval (val x) := by
  induction p generalizing y with
  | Last i =>
    rw [verin_checking.core.isolation.«at»] at h
    split at h
    case isFalse => simp at h
    have bound : i.val < lits.val.length := by scalar_tac
    obtain ⟨n,v⟩ := table i bound
    simp [Slice.index_usize,Slice.getElem?_Usize_eq,bound,ratClone] at h
    subst y; exact ⟨n,by simp [realPoly,val,v]⟩
  | More i p ih =>
    rw [verin_checking.core.isolation.«at»] at h
    split at h
    · simp at h
    have bound : i.val < lits.val.length := by scalar_tac
    obtain ⟨n,v⟩ := table i bound
    simp only [Slice.index_usize,Slice.getElem?_Usize_eq,List.getElem?_eq_getElem bound,
      core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    pair_return a,ha from h
    obtain ⟨na,ea⟩ := ih ha
    rational_return b,hb from h
    obtain ⟨nb,eb⟩ := qProductHolds run _ _ b nx na hb
    rational_return d,hd from h
    obtain ⟨nd,ed⟩ := qSumHolds run _ _ d n nb hd
    simp at h; subst y
    refine ⟨nd,?_⟩
    simp [realPoly,← ea,val,ed,eb,v]

theorem sign_eq {u v : ℝ} (a : u ≠ 0) (b : v ≠ 0) :
    sign u = sign v ↔ decide (v < 0) = decide (u < 0) := by
  rcases a.lt_or_gt with hu|hu <;> rcases b.lt_or_gt with hv|hv
  · rw [sign_neg hu,sign_neg hv]; simp [hu,hv]
  · rw [sign_neg hu,sign_pos hv]; simp [hu,hv.not_gt]
  · rw [sign_pos hu,sign_neg hv]; simp [hu.not_gt,hv]
  · rw [sign_pos hu,sign_pos hv]; simp [hu.not_gt,hv.not_gt]

theorem variations_sound (table : Table env lits) (nx : Normal x) {u : ℝ} (nu : u ≠ 0)
    (h : verin_checking.core.isolation.variations c x (decide (u < 0)) lits run = ok (.Ok n)) :
    (u :: (polys env c).map (eval (val x))).signVariations = n.val := by
  induction c generalizing n u with
  | End => rw [verin_checking.core.isolation.variations] at h; simp at h; subst n; simp [polys]
  | Step q k t ih =>
    rw [verin_checking.core.isolation.variations] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    pair_return y,hy from h
    obtain ⟨ny,ey⟩ := at_sound table nx hy
    rw [isZero y ny,bind_ok] at h
    rw [polys,List.map_cons,← ey]
    by_cases z : ratValue y = 0
    · have zero : val y = 0 := by simp [val,z]
      rw [zero,List.signVariations_cons_zero_cons]
      apply ih nu; simpa [z] using h
    have nz : val y ≠ 0 := by simpa [val] using z
    have neg : decide (ratValue y < 0) = decide (val y < 0) := by simp [val]
    simp only [z,decide_false,Bool.false_eq_true,ite_false,Rational.impl.numerator,ratNeg _ ny,neg,bind_ok] at h
    pair_return m,hm from h
    rw [List.signVariations_cons_cons_of_ne_zero _ nu nz,ih nz hm]
    simp only [sign_eq nu nz]
    split at h
    · rename_i same; simp at h; subst n; rw [ite_eq_left same,add_zero]
    · rename_i diff
      obtain ⟨j,hj,h⟩ := splitBind h
      simp at h; subst n; rw [ite_eq_right diff,Dense.plus hj]; rfl

theorem endpoint_sound (table : Table env lits) (nx : Normal x)
    (h : endpoint p c x lits run = ok (.Ok n)) :
    (realPoly env p).eval (val x) ≠ 0 ∧
    ((realPoly env p :: polys env c).map (eval (val x))).signVariations = n.val := by
  simp only [endpoint,core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return y,hy from h
  obtain ⟨ny,ey⟩ := at_sound table nx hy
  rw [isZero y ny,bind_ok] at h
  split at h
  · simp at h
  rename_i neg
  simp at neg
  rw [List.map_cons,← ey]
  have ne : val y ≠ 0 := by simpa [val] using neg
  refine ⟨ne,variations_sound (run := run) table nx ne ?_⟩
  simpa [Rational.impl.numerator,ratNeg _ ny,val] using h
