module
public import Verin.Verified.Checking.Claim.Guards

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.claim verin_checking.core.identity
open verin_checking.core.closed verin_checking.core.gaussian
open verin_polynomials.multivariate
namespace Verin.Verified.Checking.Claim
open Poly (Exec)
open Poly.Multivariate Returned Identity Reading
variable {w : Usize} {env : Environment} {run : Exec} {lits : LitTable}

private theorem factor_ok {x : GaussianPolynomial} {p : Obstruction} (h : factor x = ok p) :
    p.polynomial = x := by
  unfold factor at h
  obtain ⟨_,_,h⟩ := splitBind h
  obtain ⟨_,_,h⟩ := splitBind h
  split at h <;> simp at h <;> subst p <;> rfl

private theorem verdict {a b : Form} {l r : Subject}
    (left : Correct w env a (States env l) (atomsDefined env (root l)) (atomsDefined env (root r)))
    (right : Correct w env b (States env r) (atomsDefined env (root r)) (atomsDefined env (root l)))
    (cross : cross_products a.top a.bottom b.top b.bottom run = ok (.Ok true))
    (dom : evalPair w env a.domain ≠ 0 ↔ evalPair w env b.domain ≠ 0) :
    ∀ z, States env l z ↔ States env r z := by
  intro z
  have eq : evalPair w env a.domain ≠ 0 → evalPair w env b.domain ≠ 0 →
      evalPair w env a.top / evalPair w env a.bottom = evalPair w env b.top / evalPair w env b.bottom := by
    intro x y
    rw [div_eq_div_iff (left.pole x) (right.pole y)]
    unfold evalPair
    rw [← map_mul,← map_mul,(crossProducts left.top left.bottom right.top right.bottom cross).2.2]
  constructor
  · intro h
    have al := left.strict z h
    obtain ⟨nz,v⟩ := (left.spec z (right.coverage al)).mp h
    exact (right.spec z al).mpr ⟨dom.mp nz,(eq nz (dom.mp nz)).symm.trans v⟩
  · intro h
    have ar := right.strict z h
    obtain ⟨nz,v⟩ := (right.spec z (left.coverage ar)).mp h
    exact (left.spec z ar).mpr ⟨dom.mpr nz,(eq (dom.mpr nz) nz).trans v⟩

set_option maxHeartbeats 800000 in
/-- `expand`, `together`, the `expansion` certificate and the identity part of
    other operations: equality of values and domains, for every partial atom
    assignment. No premise about a reader, factor list, or algebra dictionary. -/
theorem expand_sound {l r : Subject} (table : Table env lits)
    (vl : ValidSubject l) (vr : ValidSubject r)
    (h : proves w l r lits run = ok (.Ok true)) : ∀ z, States env l z ↔ States env r z := by
  simp only [proves,root_ok,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return a,ha from h
  pair_return b,hb from h
  claim_return c,hc from h
  cases c
  · simp at h
  obtain ⟨x,hx,h⟩ := splitBind h
  obtain ⟨y,hy,h⟩ := splitBind h
  obtain ⟨xs,hxs,h⟩ := splitBind h
  obtain ⟨ys,hys,h⟩ := splitBind h
  claim_return d,hd from h
  cases d
  · simp at h
  obtain ⟨v,hv,h⟩ := splitBind h
  rw [checked_ok h] at hv
  have left := inspect_ok table vl ha
  have right := inspect_ok table vr hb
  have ex : xs.val = [x] := by simp [verin_polynomials.core.slice.raw.from_ref] at hxs; subst xs; simp
  have ey : ys.val = [y] := by simp [verin_polynomials.core.slice.raw.from_ref] at hys; subst ys; simp
  have vx : WellFormed w.val Lex xs := by simp [WellFormed,ex,factor_ok hx,left.domain]
  have vy : WellFormed w.val Lex ys := by simp [WellFormed,ey,factor_ok hy,right.domain]
  have result := identity_sound left.top left.bottom right.top right.bottom vx vy hc hd hv (point w env)
  apply verdict left right hc
  simpa [Avoids,ex,ey,factor_ok hx,factor_ok hy,evalPair] using result.1
