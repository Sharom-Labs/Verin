module

public import Cedar.Verified.Translation.Preservation

/-! Refusal depends on the operands of guards, never on the value being
    translated. No environment or adapter validity is needed for success. -/
@[expose] public section
namespace Cedar.Verified.Translation
open Aeneas.Std cedar_lean.translation.core

mutual
  def guardFree : Condition → Prop
    | .Truth _ => True
    | .Not p => guardFree p
    | .Connect _ ps => guardsFree ps
    | .Member a _ => domains a = .ok .Empty
    | .Compare _ a b => domains a = .ok .Empty ∧ domains b = .ok .Empty

  def guardsFree : Items Condition → Prop
    | .Empty => True
    | .One p => guardFree p
    | .Pair l r => guardsFree l ∧ guardsFree r
end

private def dummy : Env := ⟨fun _ => 0, fun _ => .real 0⟩

mutual
  theorem guardAccepted (p : Condition) (h : guardFree p) : ∃ t, condition p = .ok (some t) := by
    cases p with
    | Truth b => exact ⟨.Truth b, by simp [condition]⟩
    | Not p =>
      rw [guardFree] at h
      obtain ⟨t, ht⟩ := guardAccepted p h
      exact ⟨.Not t, by rw [condition]; simp [ht]⟩
    | Connect op ps =>
      rw [guardFree] at h
      obtain ⟨ts, ht⟩ := guardsAccepted ps h
      exact ⟨.Connect op ts, by rw [condition]; simp [ht]⟩
    | Member a dom =>
      rw [guardFree] at h
      obtain ⟨_, c, _, _, hc, _⟩ := selectValue dummy a
      exact ⟨.Member c dom, by rw [condition]; simp [total, h, hc]⟩
    | Compare rel a b =>
      rw [guardFree] at h
      obtain ⟨sa, _, _, ia, ac, ar, _⟩ := selectValue dummy a
      obtain ⟨sb, _, _, ib, bc, br, _⟩ := selectValue dummy b
      cases rel <;> cases sa <;> cases sb <;> rw [condition] <;>
        simp [total, h.1, h.2, ia, ib, ac, bc, ar, br]

  theorem guardsAccepted (ps : Items Condition) (h : guardsFree ps) :
      ∃ ts, conditions ps = .ok (some ts) := by
    cases ps with
    | Empty => exact ⟨.Empty, by simp [conditions]⟩
    | One p =>
      rw [guardsFree] at h
      obtain ⟨t, ht⟩ := guardAccepted p h
      exact ⟨.One t, by rw [conditions]; simp [ht]⟩
    | Pair l r =>
      rw [guardsFree] at h
      obtain ⟨x, hx⟩ := guardsAccepted l h.1
      obtain ⟨y, hy⟩ := guardsAccepted r h.2
      exact ⟨.Pair x y, by rw [conditions]; simp [hx, hy]⟩
end

theorem translationAccepted (expr : Expr) (guards : Items Condition) (h : guardsFree guards) :
    ∃ output, translate expr guards = .ok (some output) := by
  obtain ⟨ts, ht⟩ := guardsAccepted guards h
  obtain ⟨_, c, _, _, hc, _⟩ := selectValue dummy expr
  obtain ⟨ds, hd, _⟩ := domainResult dummy expr
  obtain ⟨cs, hj, _⟩ := joinClauses dummy ts ds
  exact ⟨⟨c, cs⟩, by simp [translate, ht, hc, hd, hj]⟩

theorem unguardedAccepted (expr : Expr) : ∃ output, translate expr .Empty = .ok (some output) :=
  translationAccepted expr .Empty (by simp [guardsFree])

end Cedar.Verified.Translation
