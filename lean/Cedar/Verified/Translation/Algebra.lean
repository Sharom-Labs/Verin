module

public import Cedar.Verified.Translation.Semantics

/-! Verified fragment: exact literals, sums, and products, including empty
    calls and arbitrary nesting. No extra domain assumptions are emitted. -/

public section
namespace Cedar.Verified.Translation

open Aeneas.Std cedar_lean.translation.core

mutual
  inductive Algebraic : Expr → Prop where
    | literal (id) (neg nn) : Algebraic (.mk (.Literal id neg) nn)
    | arithmetic (op) (nn) {args} : AlgebraicArgs args → Algebraic (.mk (.Arithmetic op args) nn)

  inductive AlgebraicArgs : Items Expr → Prop where
    | empty : AlgebraicArgs .Empty
    | one {arg} : Algebraic arg → AlgebraicArgs (.One arg)
    | pair {left right} : AlgebraicArgs left → AlgebraicArgs right → AlgebraicArgs (.Pair left right)
end

mutual
  theorem algebraValue (env : Env) {expr : Expr} (h : Algebraic expr) :
      ∃ ast, value expr .Complex = .ok ast ∧
        astValue env ast = some (.complex (sourceValue env expr)) ∧
        domains expr = .ok .Empty ∧ sourceDefined env expr := by
    cases h with
    | literal id neg nn =>
      exact ⟨.Literal id .Complex, by simp [value], by simp [astValue, sourceValue],
        by simp [domains], by simp [sourceDefined]⟩
    | arithmetic op nn args =>
      obtain ⟨ts, ht, he, hd, hs⟩ := algebraArgs env op args
      refine ⟨.Arithmetic op .Complex ts, ?_, ?_, ?_, ?_⟩
      · simp [value, ht]
      · simpa [astValue, sourceValue] using he
      · simp [domains, hd]
      · simpa [sourceDefined] using hs

  theorem algebraArgs (env : Env) (op : Arithmetic) {args : Items Expr} (h : AlgebraicArgs args) :
      ∃ asts, values args .Complex = .ok asts ∧
        astValues env op .Complex asts = some (.complex (sourceValues env op args)) ∧
        children args = .ok .Empty ∧ argsDefined env args := by
    cases h with
    | empty =>
      exact ⟨.Empty, by simp [values], by simp [astValues, sourceValues],
        by simp [children], by simp [argsDefined]⟩
    | one arg =>
      obtain ⟨t, ht, he, hd, hs⟩ := algebraValue env arg
      exact ⟨.One t, by simp [values, ht], by simpa [astValues, sourceValues] using he,
        by simp [children, hd], by simpa [argsDefined] using hs⟩
    | pair left right =>
      obtain ⟨l, hl, el, dl, sl⟩ := algebraArgs env op left
      obtain ⟨r, hr, er, dr, sr⟩ := algebraArgs env op right
      exact ⟨.Pair l r, by simp [values, hl, hr], by simp [astValues, sourceValues, el, er],
        by simp [children, dl, dr, joined], by simp [argsDefined, sl, sr]⟩
end

/-- End-to-end preservation by the extracted entry point, not just by
    its value emitter. In this fragment the exact domain is unrestricted. -/
theorem algebraTranslation (env : Env) {expr : Expr} (h : Algebraic expr) :
    ∃ output, translate expr .Empty = .ok (some output) ∧
      PreservesMeaning env expr .Empty output := by
  obtain ⟨ast, hv, he, hd, hs⟩ := algebraValue env h
  refine ⟨⟨ast, .Empty⟩, ?_, ?_⟩
  · simp [translate, conditions, joined, hv, hd]
  · exact ⟨⟨[], by simp [astProps]⟩,
      by simp [targetDomain, sourceDomain, astProps, sourceProps, AllTrue, hs],
      fun _ => he⟩

end Cedar.Verified.Translation
