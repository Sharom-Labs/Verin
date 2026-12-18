module

public import Verin.Extracted.Translation.Model
public import Verin.Rules.Simplification

/-! Semantics of the actual Aeneas types, not a second implementation of
    the translator. The context adapter must interpret each atom ID by the
    exact number or scoped variable it names, and justify stored sign facts. -/

@[expose] public noncomputable section
namespace Verin.Verified.Translation

open verin_lean.translation.core
open scoped ComplexOrder
local instance (p : Prop) : Decidable p := Classical.propDecidable p

inductive Scalar where
  | real (value : ℝ)
  | complex (value : ℂ)

def Scalar.toComplex : Scalar → ℂ
  | .real r => r
  | .complex z => z

structure Env where
  literal : Aeneas.Std.Usize → ℚ
  symbol : Aeneas.Std.Usize → Scalar

def unit : Arithmetic → ℂ
  | .Sum => 0
  | .Product => 1

def combine : Arithmetic → ℂ → ℂ → ℂ
  | .Sum => (· + ·)
  | .Product => (· * ·)

def complexFunction : Function → ℂ → ℂ
  | .Sin => Complex.sin
  | .Cos => Complex.cos
  | .Sinh => Complex.sinh
  | .Cosh => Complex.cosh
  | .Exp => Complex.exp
  | .Log => Complex.log
  | .Tan => Complex.tan
  | .Magnitude => fun z => ↑‖z‖

def realFunction : Function → ℝ → ℝ
  | .Sin => Real.sin
  | .Cos => Real.cos
  | .Sinh => Real.sinh
  | .Cosh => Real.cosh
  | .Exp => Real.exp
  | .Log => Real.log
  | .Tan => Real.tan
  | .Magnitude => abs

def relation : Relation → ℂ → ℂ → Prop
  | .Equal => (· = ·)
  | .NotEqual => (· ≠ ·)
  | .Less => (· < ·)
  | .LessEqual => (· ≤ ·)
  | .Greater => (· > ·)
  | .GreaterEqual => (· ≥ ·)

def member (z : ℂ) : Domain → Prop
  | .Complexes => True
  | .Reals => z.im = 0
  | .Rationals => ∃ q : ℚ, z = ↑q
  | .Integers => ∃ n : ℤ, z = ↑n
  | .Naturals => ∃ n : ℕ, z = ↑n
  | .PositiveReals => 0 < z
  | .NonnegativeReals => 0 ≤ z
  | .NegativeReals => z < 0
  | .NonpositiveReals => z ≤ 0

def connect : Connective → List Prop → Prop
  | .And, ps => ps.foldr And True
  | .Or, ps => ps.foldr Or False
  | .Implies, [p, q] => p → q
  | .Implies, _ => False

mutual
  /-- Value before imposing definedness. Match the Verin operations over ℂ,
      not the choices of real functions made by the translator. -/
  def sourceValue (env : Env) : Expr → ℂ
    | .mk (.Literal id _) _ => ↑(env.literal id)
    | .mk (.Variable id _) _ => (env.symbol id).toComplex
    | .mk (.Arithmetic op args) _ => sourceValues env op args
    | .mk (.Power base exp) _ => sourceValue env base ^ sourceValue env exp
    | .mk (.Apply fn arg) _ => complexFunction fn (sourceValue env arg)

  def sourceValues (env : Env) (op : Arithmetic) : Items Expr → ℂ
    | .Empty => unit op
    | .One arg => sourceValue env arg
    | .Pair left right => combine op (sourceValues env op left) (sourceValues env op right)
end

mutual
  def sourceDefined (env : Env) : Expr → Prop
    | .mk (.Literal ..) _ | .mk (.Variable ..) _ => True
    | .mk (.Arithmetic _ args) _ => argsDefined env args
    | .mk (.Power base exp) _ => sourceDefined env base ∧ sourceDefined env exp ∧
        Verin.Rules.PowerDefined (sourceValue env base) (sourceValue env exp)
    | .mk (.Apply fn arg) _ => sourceDefined env arg ∧
        match fn with
        | .Log => sourceValue env arg ≠ 0
        | .Tan => Complex.cos (sourceValue env arg) ≠ 0
        | _ => True

  def argsDefined (env : Env) : Items Expr → Prop
    | .Empty => True
    | .One arg => sourceDefined env arg
    | .Pair left right => argsDefined env left ∧ argsDefined env right
end

mutual
  /-- `none` means a malformed or ill-typed guard, not false. Definedness
      propagates through negation and the other propositional operators. -/
  def sourceProp (env : Env) : Condition → Option Prop
    | .Truth b => some (b = true)
    | .Connect op ps => (sourceProps env ps).map (connect op)
    | .Not p => (sourceProp env p).map Not
    | .Compare rel a b => if sourceDefined env a ∧ sourceDefined env b then
        some (relation rel (sourceValue env a) (sourceValue env b)) else none
    | .Member a dom => if sourceDefined env a then some (member (sourceValue env a) dom)
        else none

  def sourceProps (env : Env) : Items Condition → Option (List Prop)
    | .Empty => some []
    | .One p => (sourceProp env p).map fun q => [q]
    | .Pair left right => do
        let l ← sourceProps env left
        let r ← sourceProps env right
        some (l ++ r)
end

/- Interpret emitted arithmetic syntax, including its real-vs-complex
    elaboration choices. Partiality is represented by separate propositions. -/
mutual
  def astValue (env : Env) : Ast → Option Scalar
    | .Literal id .Complex => some (.complex ↑(env.literal id))
    | .Literal id .Real => some (.real ↑(env.literal id))
    | .Variable id => some (env.symbol id)
    | .Cast a => do
        let .real r ← astValue env a | none
        some (.complex ↑r)
    | .Arithmetic op sort args => astValues env op sort args
    | .Power a b => do
        let .complex x ← astValue env a | none
        let .complex y ← astValue env b | none
        some (.complex (x ^ y))
    | .Apply fn .Complex a => do
        let .complex x ← astValue env a | none
        some (.complex (complexFunction fn x))
    | .Apply fn .Real a => do
        let .real x ← astValue env a | none
        some (.real (realFunction fn x))
    | _ => none

  def astValues (env : Env) (op : Arithmetic) (sort : «Sort») : Items Ast → Option Scalar
    | .Empty => some (match sort with | .Complex => .complex (unit op) | .Real => .real (unit op).re)
    | .One arg => astValue env arg
    | .Pair left right => do
        let l ← astValues env op sort left
        let r ← astValues env op sort right
        match sort, l, r with
        | .Complex, .complex x, .complex y => some (.complex (combine op x y))
        | .Real, .real x, .real y => some (.real (match op with | .Sum => x + y | .Product => x * y))
        | _, _, _ => none
end

mutual
  def astProp (env : Env) : Ast → Option Prop
    | .Truth b => some (b = true)
    | .Connect op ps => (astProps env ps).map (connect op)
    | .Not p => (astProp env p).map Not
    | .Compare rel a b => do
        let x ← astValue env a
        let y ← astValue env b
        match x, y with
        | .real x, .real y => some (relation rel ↑x ↑y)
        | .complex x, .complex y => some (relation rel x y)
        | _, _ => none
    | .Member a dom => do
        let .complex z ← astValue env a | none
        some (member z dom)
    | .Nonzero a => do
        let .complex z ← astValue env a | none
        some (z ≠ 0)
    | .PowerDefined a b => do
        let .complex x ← astValue env a | none
        let .complex y ← astValue env b | none
        some (Verin.Rules.PowerDefined x y)
    | _ => none

  def astProps (env : Env) : Items Ast → Option (List Prop)
    | .Empty => some []
    | .One p => (astProp env p).map fun q => [q]
    | .Pair left right => do
        let l ← astProps env left
        let r ← astProps env right
        some (l ++ r)
end

def AllTrue (ps : List Prop) : Prop := ps.foldr And True

def sourceDomain (env : Env) (expr : Expr) (guards : Items Condition) : Prop :=
  sourceDefined env expr ∧ ∃ ps, sourceProps env guards = some ps ∧ AllTrue ps

def targetDomain (env : Env) (output : Translated) : Prop :=
  ∃ ps, astProps env output.defined = some ps ∧ AllTrue ps

/- Trusted adapter contract. `nonnegative` is only a soundness hint, so
    leaving it false for an actually positive value is always allowed. -/
mutual
  def validExpr (env : Env) : Expr → Prop
    | .mk kind nn =>
      (nn = true → sourceDefined env (.mk kind nn) → 0 ≤ sourceValue env (.mk kind nn)) ∧
      match kind with
      | .Literal id neg => (neg = true ↔ env.literal id < 0)
      | .Variable id sort => match sort, env.symbol id with
          | .Real, .real _ | .Complex, .complex _ => True
          | _, _ => False
      | .Arithmetic _ args => validArgs env args
      | .Power a b => validExpr env a ∧ validExpr env b
      | .Apply _ arg => validExpr env arg

  def validArgs (env : Env) : Items Expr → Prop
    | .Empty => True
    | .One expr => validExpr env expr
    | .Pair left right => validArgs env left ∧ validArgs env right
end

mutual
  def validGuard (env : Env) : Condition → Prop
    | .Truth _ => True
    | .Connect _ ps => validGuards env ps
    | .Not p => validGuard env p
    | .Compare _ a b => validExpr env a ∧ validExpr env b
    | .Member a _ => validExpr env a

  def validGuards (env : Env) : Items Condition → Prop
    | .Empty => True
    | .One p => validGuard env p
    | .Pair left right => validGuards env left ∧ validGuards env right
end

/-- The precise preservation theorem to finish. On successful translation
    every emitted obligation is well-typed, and their conjunction is exactly
    the Verin domain of the guarded expression, in both directions. On that
    domain the Lean value is well-typed and equals the source value. -/
def PreservesMeaning (env : Env) (expr : Expr) (guards : Items Condition)
    (output : Translated) : Prop :=
  (∃ ps, astProps env output.defined = some ps) ∧
  (targetDomain env output ↔ sourceDomain env expr guards) ∧
  (sourceDomain env expr guards → astValue env output.value = some (.complex (sourceValue env expr)))

/-- Verin has no junk value: outside the domain there is no denotation. -/
def sourceDenotation (env : Env) (expr : Expr) (guards : Items Condition) : Option ℂ :=
  if sourceDomain env expr guards then some (sourceValue env expr) else none

def targetDenotation (env : Env) (output : Translated) : Option ℂ :=
  if targetDomain env output then (astValue env output.value).map Scalar.toComplex else none

theorem sameDenotation {env expr guards output} (h : PreservesMeaning env expr guards output) :
    targetDenotation env output = sourceDenotation env expr guards := by
  by_cases inside : sourceDomain env expr guards
  · simp [targetDenotation, sourceDenotation, h.2.1.mpr inside, inside, h.2.2 inside, Scalar.toComplex]
  · have outside : ¬ targetDomain env output := fun ht => inside (h.2.1.mp ht)
    simp [targetDenotation, sourceDenotation, outside, inside]

end Verin.Verified.Translation
