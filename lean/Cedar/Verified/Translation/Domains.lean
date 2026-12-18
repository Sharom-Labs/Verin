module

public import Cedar.Verified.Translation.Values

/-! Recursive domain clauses. Child obligations are conjoined even when
    the operation contributes no obligation of its own. A parent clause
    is typed everywhere but needs its intended truth value only after
    the child obligations hold. -/
public section
namespace Cedar.Verified.Translation
open Aeneas.Std cedar_lean.translation.core

@[expose] def Represents (env : Env) (cs : Items Ast) (p : Prop) : Prop :=
  ∃ ps, astProps env cs = some ps ∧ (AllTrue ps ↔ p)

theorem allAppend (ps qs : List Prop) : AllTrue (ps ++ qs) ↔ AllTrue ps ∧ AllTrue qs := by
  unfold AllTrue
  induction ps with
  | nil => simp
  | cons p ps ih => simp [ih, and_assoc]

theorem joinClauses (env : Env) (l r : Items Ast) :
    ∃ cs, joined l r = .ok cs ∧ ∀ ps qs, astProps env l = some ps → astProps env r = some qs →
      astProps env cs = some (ps ++ qs) := by
  cases l <;> cases r <;> simp [joined] <;> intro ps qs hl hr
  all_goals first
    | rw [astProps, hl, hr]; rfl
    | simp [astProps] at hl hr ⊢; grind

private theorem combineClauses (env : Env) (l r : Items Ast) :
    ∃ cs, joined l r = .ok cs ∧ ∀ p q, Represents env l p → Represents env r q →
      Represents env cs (p ∧ q) := by
  obtain ⟨cs, h, he⟩ := joinClauses env l r
  refine ⟨cs, h, ?_⟩
  rintro p q ⟨ps, hp, ep⟩ ⟨qs, hq, eq⟩
  exact ⟨_, he ps qs hp hq, by rw [allAppend, ep, eq]⟩

private theorem extend (env : Env) (l : Items Ast) (a : Ast) :
    ∃ cs, joined l (.One a) = .ok cs ∧ ∀ p q, Represents env l p →
      (∃ t, astProp env a = some t ∧ (p → (t ↔ q))) → Represents env cs (p ∧ q) := by
  obtain ⟨cs, h, he⟩ := joinClauses env l (.One a)
  refine ⟨cs, h, ?_⟩
  rintro p q ⟨ps, hp, ep⟩ ⟨t, ht, et⟩
  refine ⟨_, he ps [t] hp (by simp [astProps, ht]), ?_⟩
  rw [allAppend, ep]
  simp [AllTrue]
  exact et

private theorem noClause (l : Items Ast) : joined l .Empty = .ok l := by
  cases l <;> simp [joined]

private theorem negativePower (x : ℂ) (q : ℚ) (hq : q < 0) :
    Cedar.Rules.PowerDefined x q ↔ x ≠ 0 := by
  have h : (q : ℝ) < 0 := by exact_mod_cast hq
  apply Cedar.Rules.nonpositiveDomain
  · simpa using h.le
  · exact_mod_cast hq.ne

private theorem positivePower (x : ℂ) (q : ℚ) (hq : 0 ≤ q) :
    Cedar.Rules.PowerDefined x q := by
  have h : (0 : ℝ) ≤ q := by exact_mod_cast hq
  simpa using Cedar.Rules.nonnegativeDomain x q h

private theorem powerClauses (env : Env) (a b : Expr) (nn : Bool) (l r : Items Ast)
    (hl : domains a = .ok l) (hr : domains b = .ok r)
    (el : validExpr env a → Represents env l (sourceDefined env a))
    (er : validExpr env b → Represents env r (sourceDefined env b)) :
    ∃ cs, domains (.mk (.Power a b) nn) = .ok cs ∧
      (validExpr env (.mk (.Power a b) nn) → Represents env cs (sourceDefined env (.mk (.Power a b) nn))) := by
  obtain ⟨_, x, _, _, hx, _, ex, _⟩ := selectValue env a
  obtain ⟨_, y, _, _, hy, _, ey, _⟩ := selectValue env b
  obtain ⟨both, hj, ej⟩ := combineClauses env l r
  have pair (ha : validExpr env a) (hb : validExpr env b) := ej _ _ (el ha) (er hb)
  obtain ⟨sym, hs, es⟩ := extend env both (.PowerDefined x y)
  have symbolic : validExpr env (.mk (.Power a b) nn) →
      Represents env sym (sourceDefined env (.mk (.Power a b) nn)) := by
    intro hv
    simp only [validExpr] at hv
    obtain ⟨u, hu, eu⟩ := ex hv.2.1
    obtain ⟨v, hv', ev⟩ := ey hv.2.2
    rw [sourceDefined, ← and_assoc]
    refine es _ _ (pair hv.2.1 hv.2.2) ⟨Cedar.Rules.PowerDefined u v, by simp [astProp, hu, hv'], ?_⟩
    intro h
    rw [eu h.1, ev h.2]
  rcases b with ⟨k, sign⟩
  cases k with
  | Literal i neg =>
    cases neg with
    | false =>
      refine ⟨both, ?_, ?_⟩
      · rw [domains]; simp [Expr.kind, hl, hr, hj, noClause]
      · intro hv
        rw [validExpr] at hv
        obtain ⟨ha, hb⟩ := hv.2
        have h := hb
        simp [validExpr] at h
        rw [sourceDefined, sourceValue, iff_true_intro (positivePower _ _ h.2), and_true]
        exact pair ha hb
    | true =>
      obtain ⟨cs, hcs, ecs⟩ := extend env both (.Nonzero x)
      refine ⟨cs, ?_, ?_⟩
      · rw [domains]; simp [Expr.kind, hx, hl, hr, hj, hcs]
      · intro hv
        rw [validExpr] at hv
        obtain ⟨ha, hb⟩ := hv.2
        have h := hb
        simp [validExpr] at h
        obtain ⟨u, hu, eu⟩ := ex ha
        rw [sourceDefined, ← and_assoc, sourceValue, negativePower _ _ h.2]
        exact ecs _ _ (pair ha hb) ⟨u ≠ 0, by simp [astProp, hu], fun d => by rw [eu d.1]⟩
  | _ => exact ⟨sym, by rw [domains]; simp [Expr.kind, hx, hy, hl, hr, hj, hs], symbolic⟩

private theorem callClauses (env : Env) (f : Function) (a : Expr) (nn : Bool) (l : Items Ast)
    (hl : domains a = .ok l) (el : validExpr env a → Represents env l (sourceDefined env a)) :
    ∃ cs, domains (.mk (.Apply f a) nn) = .ok cs ∧
      (validExpr env (.mk (.Apply f a) nn) → Represents env cs (sourceDefined env (.mk (.Apply f a) nn))) := by
  cases f with
  | Log =>
    obtain ⟨_, x, _, _, hx, _, ex, _⟩ := selectValue env a
    obtain ⟨cs, hcs, ecs⟩ := extend env l (.Nonzero x)
    refine ⟨cs, by rw [domains]; simp [Expr.kind, hx, hl, hcs], ?_⟩
    intro hv
    rw [validExpr] at hv
    obtain ⟨u, hu, eu⟩ := ex hv.2
    rw [sourceDefined]
    exact ecs _ _ (el hv.2) ⟨u ≠ 0, by simp [astProp, hu], fun d => by rw [eu d]⟩
  | Tan =>
    obtain ⟨_, x, _, _, hx, _, ex, _⟩ := selectValue env (.mk (.Apply .Cos a) false)
    rw [value] at hx
    simp only [Expr.kind] at hx
    obtain ⟨cs, hcs, ecs⟩ := extend env l (.Nonzero x)
    refine ⟨cs, by rw [domains]; simp [Expr.kind, hx, hl, hcs], ?_⟩
    intro hv
    rw [validExpr] at hv
    obtain ⟨u, hu, eu⟩ := ex (by simpa [validExpr] using hv.2)
    simp [sourceDefined, sourceValue, complexFunction] at eu
    rw [sourceDefined]
    exact ecs _ _ (el hv.2) ⟨u ≠ 0, by simp [astProp, hu], fun d => by rw [eu d]⟩
  | _ =>
    refine ⟨l, by rw [domains]; simp [Expr.kind, hl, noClause], ?_⟩
    intro hv
    rw [validExpr] at hv
    simpa [sourceDefined] using el hv.2

mutual
  theorem domainResult (env : Env) (a : Expr) :
      ∃ cs, domains a = .ok cs ∧ (validExpr env a → Represents env cs (sourceDefined env a)) := by
    rcases a with ⟨kind, nn⟩
    cases kind with
    | Literal | Variable =>
      exact ⟨.Empty, by simp [domains], by simp [Represents, astProps, sourceDefined, AllTrue]⟩
    | Arithmetic op args =>
      obtain ⟨cs, h, e⟩ := childResult env args
      refine ⟨cs, by simp [domains, h], ?_⟩
      intro hv
      rw [validExpr] at hv
      simpa [sourceDefined] using e hv.2
    | Apply f a =>
      obtain ⟨l, hl, el⟩ := domainResult env a
      exact callClauses env f a nn l hl el
    | Power a b =>
      obtain ⟨l, hl, el⟩ := domainResult env a
      obtain ⟨r, hr, er⟩ := domainResult env b
      exact powerClauses env a b nn l r hl hr el er

  theorem childResult (env : Env) (args : Items Expr) :
      ∃ cs, children args = .ok cs ∧ (validArgs env args → Represents env cs (argsDefined env args)) := by
    cases args with
    | Empty => exact ⟨.Empty, by simp [children], by simp [Represents, astProps, argsDefined, AllTrue]⟩
    | One a => simpa [children, validArgs, argsDefined] using domainResult env a
    | Pair l r =>
      obtain ⟨x, hx, ex⟩ := childResult env l
      obtain ⟨y, hy, ey⟩ := childResult env r
      obtain ⟨cs, h, e⟩ := combineClauses env x y
      refine ⟨cs, by simp [children, hx, hy, h], ?_⟩
      intro hv
      rw [validArgs] at hv
      rw [argsDefined]
      exact e _ _ (ex hv.1) (ey hv.2)
end

theorem primitiveDomains :
    ∀ env expr clauses, validExpr env expr → domains expr = .ok clauses →
      ∃ props, astProps env clauses = some props ∧ (AllTrue props ↔ sourceDefined env expr) := by
  intro env expr clauses hv hd
  obtain ⟨cs, h, e⟩ := domainResult env expr
  rw [← Result.ok_injective (h.symm.trans hd)]
  exact e hv

end Cedar.Verified.Translation
